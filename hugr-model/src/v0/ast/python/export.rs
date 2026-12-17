use pyo3::{
    Bound, PyAny, PyResult, Python,
    types::{PyAnyMethods, PyModule, PyTuple},
};
use rustc_hash::FxHashMap;
use std::sync::Arc;

use super::super::{
    Module, Node, Operation, Package, Param, Region, SeqPart, Symbol, SymbolIdent, Term,
};
use super::version_into_python;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum TermKey<'ast> {
    Apply(&'ast SymbolIdent, *const Term, usize),
    List(*const SeqPart, usize),
    Tuple(*const SeqPart, usize),
    Func(*const Region),
}

impl<'ast> TermKey<'ast> {
    fn new(term: &'ast Term) -> Option<Self> {
        Some(match term {
            Term::Apply(symbol, args) => Self::Apply(symbol, args.as_ptr(), args.len()),
            Term::List(parts) => Self::List(parts.as_ptr(), parts.len()),
            Term::Tuple(parts) => Self::Tuple(parts.as_ptr(), parts.len()),
            Term::Func(region) => Self::Func(Arc::as_ptr(region)),
            _ => return None,
        })
    }
}

/// Conversion helper from the Rust AST representation to Python ``hugr.model``.
///
/// Reuses Python class instances across repeated type terms, all other objects (such as nodes,
/// regions, symbols, etc.) have distinct class instances.
///
/// Note: The AST lifetime ensures that the AST Term backing allocation identities stay valid for
/// the duration of the conversion.
pub struct PythonExport<'ast, 'py> {
    module: Bound<'py, PyModule>,
    classes: FxHashMap<&'static str, Bound<'py, PyAny>>,
    terms: FxHashMap<TermKey<'ast>, Bound<'py, PyAny>>,
}

impl<'ast, 'py> PythonExport<'ast, 'py> {
    /// Create a conversion context in the attached Python interpreter.
    pub fn new(py: Python<'py>) -> PyResult<Self> {
        Ok(Self {
            module: py.import("hugr.model")?,
            classes: FxHashMap::default(),
            terms: FxHashMap::default(),
        })
    }

    fn class(&mut self, name: &'static str) -> PyResult<Bound<'py, PyAny>> {
        if let Some(class) = self.classes.get(name) {
            return Ok(class.clone());
        }
        let class = self.module.getattr(name)?;
        self.classes.insert(name, class.clone());
        Ok(class)
    }

    /// Convert a package.
    ///
    /// Note: Repeated Terms may share Python objects across modules.
    pub fn package(&mut self, package: &'ast Package) -> PyResult<Bound<'py, PyAny>> {
        let modules = package
            .modules
            .iter()
            .map(|m| self.module(m))
            .collect::<PyResult<Vec<_>>>()?;
        let modules = PyTuple::new(self.module.py(), modules)?;
        self.class("Package")?.call1((modules,))
    }

    /// Convert a module.
    pub fn module(&mut self, module: &'ast Module) -> PyResult<Bound<'py, PyAny>> {
        let root = self.region(&module.root)?;
        self.class("Module")?.call1((root,))
    }

    /// Construct the Python variant of the given term, reusing Python class instances across
    /// repeated terms.
    pub fn term(&mut self, term: &'ast Term) -> PyResult<Bound<'py, PyAny>> {
        let key = TermKey::new(term);
        if let Some(cached) = key.and_then(|key| self.terms.get(&key)) {
            return Ok(cached.clone());
        }
        let object = match term {
            Term::Wildcard => self.class("Wildcard")?.call0()?,
            Term::Var(name) => self.class("Var")?.call1((name.as_ref(),))?,
            Term::Apply(symbol, args) => {
                let args = self.terms(args)?;
                self.class("Apply")?.call1((symbol, args))?
            }
            Term::List(parts) => {
                let parts = self.parts(parts)?;
                self.class("List")?.call1((parts,))?
            }
            Term::Tuple(parts) => {
                let parts = self.parts(parts)?;
                self.class("Tuple")?.call1((parts,))?
            }
            Term::Literal(value) => self.class("Literal")?.call1((value,))?,
            Term::Func(region) => {
                let region = self.region(region)?;
                self.class("Func")?.call1((region,))?
            }
        };
        if let Some(key) = key {
            self.terms.insert(key, object.clone());
        }
        Ok(object)
    }

    fn terms(&mut self, terms: &'ast [Term]) -> PyResult<Bound<'py, PyTuple>> {
        let terms = terms
            .iter()
            .map(|term| self.term(term))
            .collect::<PyResult<Vec<_>>>()?;
        PyTuple::new(self.module.py(), terms)
    }

    fn parts(&mut self, parts: &'ast [SeqPart]) -> PyResult<Bound<'py, PyTuple>> {
        let parts = parts
            .iter()
            .map(|part| self.seq_part(part))
            .collect::<PyResult<Vec<_>>>()?;
        PyTuple::new(self.module.py(), parts)
    }

    /// Convert a sequence item or splice.
    pub fn seq_part(&mut self, part: &'ast SeqPart) -> PyResult<Bound<'py, PyAny>> {
        match part {
            SeqPart::Item(term) => self.term(term),
            SeqPart::Splice(term) => {
                let term = self.term(term)?;
                self.class("Splice")?.call1((term,))
            }
        }
    }

    fn optional_term(&mut self, term: &'ast Option<Term>) -> PyResult<Option<Bound<'py, PyAny>>> {
        term.as_ref().map(|term| self.term(term)).transpose()
    }

    /// Convert a parameter.
    pub fn param(&mut self, param: &'ast Param) -> PyResult<Bound<'py, PyAny>> {
        let typ = self.term(&param.r#type)?;
        self.class("Param")?.call1((param.name.as_ref(), typ))
    }

    /// Convert a symbol and its signature, constraints and parameters.
    pub fn symbol(&mut self, symbol: &'ast Symbol) -> PyResult<Bound<'py, PyAny>> {
        let params = symbol
            .params
            .iter()
            .map(|p| self.param(p))
            .collect::<PyResult<Vec<_>>>()?;
        let params = PyTuple::new(self.module.py(), params)?;
        let constraints = self.terms(&symbol.constraints)?;
        let signature = self.term(&symbol.signature)?;
        let version = version_into_python(symbol.version.as_ref(), self.module.py())?;
        self.class("Symbol")?.call1((
            symbol.name.as_ref(),
            &symbol.visibility,
            params,
            constraints,
            signature,
            version,
        ))
    }

    /// Convert a node operation.
    pub fn operation(&mut self, operation: &'ast Operation) -> PyResult<Bound<'py, PyAny>> {
        match operation {
            Operation::Invalid => self.class("InvalidOp")?.call0(),
            Operation::Dfg => self.class("Dfg")?.call0(),
            Operation::Cfg => self.class("Cfg")?.call0(),
            Operation::Block => self.class("Block")?.call0(),
            Operation::TailLoop => self.class("TailLoop")?.call0(),
            Operation::Conditional => self.class("Conditional")?.call0(),
            Operation::DefineFunc(symbol)
            | Operation::DeclareFunc(symbol)
            | Operation::DeclareAlias(symbol)
            | Operation::DeclareConstructor(symbol)
            | Operation::DeclareOperation(symbol) => {
                let class = match operation {
                    Operation::DefineFunc(_) => "DefineFunc",
                    Operation::DeclareFunc(_) => "DeclareFunc",
                    Operation::DeclareAlias(_) => "DeclareAlias",
                    Operation::DeclareConstructor(_) => "DeclareConstructor",
                    Operation::DeclareOperation(_) => "DeclareOperation",
                    _ => unreachable!(),
                };
                let symbol = self.symbol(symbol)?;
                self.class(class)?.call1((symbol,))
            }
            Operation::DefineAlias(symbol, value) => {
                let symbol = self.symbol(symbol)?;
                let value = self.term(value)?;
                self.class("DefineAlias")?.call1((symbol, value))
            }
            Operation::Custom(term) => {
                let term = self.term(term)?;
                self.class("CustomOp")?.call1((term,))
            }
            Operation::Import(name) => {
                let version = version_into_python(name.version.as_ref(), self.module.py())?;
                self.class("Import")?.call1((name.name.as_ref(), version))
            }
        }
    }

    /// Convert a graph node.
    pub fn node(&mut self, node: &'ast Node) -> PyResult<Bound<'py, PyAny>> {
        let operation = self.operation(&node.operation)?;
        let regions = node
            .regions
            .iter()
            .map(|r| self.region(r))
            .collect::<PyResult<Vec<_>>>()?;
        let regions = PyTuple::new(self.module.py(), regions)?;
        let inputs = PyTuple::new(self.module.py(), node.inputs.iter())?;
        let outputs = PyTuple::new(self.module.py(), node.outputs.iter())?;
        let meta = self.terms(&node.meta)?;
        let signature = self.optional_term(&node.signature)?;
        self.class("Node")?
            .call1((operation, inputs, outputs, regions, meta, signature))
    }

    /// Convert a region.
    pub fn region(&mut self, region: &'ast Region) -> PyResult<Bound<'py, PyAny>> {
        let children = region
            .children
            .iter()
            .map(|n| self.node(n))
            .collect::<PyResult<Vec<_>>>()?;
        let children = PyTuple::new(self.module.py(), children)?;
        let sources = PyTuple::new(self.module.py(), region.sources.iter())?;
        let targets = PyTuple::new(self.module.py(), region.targets.iter())?;
        let meta = self.terms(&region.meta)?;
        let signature = self.optional_term(&region.signature)?;
        self.class("Region")?
            .call1((region.kind, sources, targets, children, meta, signature))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v0::SymbolName;

    #[test]
    fn term_keys_include_symbols_versions_and_variants() {
        let args: Arc<[Term]> = vec![Term::Wildcard].into();
        let symbol = SymbolIdent {
            name: SymbolName::new("test.first"),
            version: None,
        };
        let first = Term::Apply(symbol.clone(), args.clone());
        let clone = first.clone();
        let other_symbol = Term::Apply(
            SymbolIdent {
                name: SymbolName::new("test.second"),
                version: None,
            },
            args.clone(),
        );
        let other_version = Term::Apply(
            SymbolIdent {
                version: Some(semver::Version::new(1, 0, 0)),
                ..symbol
            },
            args,
        );
        assert!(TermKey::new(&first) == TermKey::new(&clone));
        assert!(TermKey::new(&first) != TermKey::new(&other_symbol));
        assert!(TermKey::new(&first) != TermKey::new(&other_version));

        let parts: Arc<[SeqPart]> = vec![SeqPart::Item(Term::Wildcard)].into();
        let list = Term::List(parts.clone());
        let tuple = Term::Tuple(parts);
        assert!(TermKey::new(&list) != TermKey::new(&tuple));
    }
}
