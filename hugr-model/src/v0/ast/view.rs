use std::sync::Arc;

use super::{
    LinkName, Module, Node, Operation, Param, Region, SeqPart, Symbol, SymbolIdent, SymbolName,
    Term, VarName,
};
use crate::v0::table::{self, View};

/// Export helper that preserves shared term storage.
///
/// Each term ID is expanded once. Cloning the cached term then shares its
/// reference-counted children without retaining the source table's arena.
/// [`table::Module::as_ast`] creates one context for the entire module.
pub struct AstExport<'a> {
    module: &'a table::Module<'a>,
    terms: Vec<Option<Term>>,
    /// Whether the term at the index is currently being visited, used to avoid infinite recursion
    /// on cyclic terms.
    visiting: Vec<bool>,
}

impl<'a> AstExport<'a> {
    /// Create a fresh conversion context for one module.
    pub fn new(module: &'a table::Module<'a>) -> Self {
        Self {
            module,
            terms: vec![None; module.terms.len()],
            visiting: vec![false; module.terms.len()],
        }
    }

    /// Convert the root region and all reachable nodes and terms.
    pub fn module(&mut self) -> Option<Module> {
        Some(Module {
            root: self.region(self.module.root)?,
        })
    }

    /// Convert a term, reusing an earlier expansion of the same ID.
    ///
    /// The invalid sentinel ID becomes a [`Term::Wildcard`] similar to [`table::Module::get_term`].
    /// Other out-of-bounds IDs and cyclic term references return `None`.
    pub fn term(&mut self, id: table::TermId) -> Option<Term> {
        if !id.is_valid() {
            return self.term_data(id);
        }
        if let Some(cached) = self.terms.get(id.index())?.as_ref() {
            return Some(cached.clone());
        }
        if std::mem::replace(&mut self.visiting[id.index()], true) {
            return None;
        }
        let result = self.term_data(id);
        self.visiting[id.index()] = false;
        self.terms[id.index()] = result.clone();
        result
    }

    fn term_data(&mut self, id: table::TermId) -> Option<Term> {
        let term = self.module.get_term(id)?;
        Some(match term {
            table::Term::Wildcard => Term::Wildcard,
            table::Term::Var(var) => Term::Var(self.module.view(*var)?),
            table::Term::Apply(symbol, terms) => {
                let symbol = self.module.view(*symbol)?;
                let terms = self.term_slice(terms)?.into();
                Term::Apply(symbol, terms)
            }
            table::Term::Func(region_id) => Term::Func(Arc::new(self.region(*region_id)?)),
            table::Term::List(list_parts) => Term::List(self.seq_parts(list_parts)?.into()),
            table::Term::Literal(literal) => Term::Literal(literal.clone()),
            table::Term::Tuple(tuple_parts) => Term::Tuple(self.seq_parts(tuple_parts)?.into()),
        })
    }

    fn term_slice(&mut self, ids: &[table::TermId]) -> Option<Vec<Term>> {
        ids.iter().map(|id| self.term(*id)).collect()
    }

    fn seq_parts(&mut self, parts: &[table::SeqPart]) -> Option<Vec<SeqPart>> {
        parts.iter().map(|part| self.seq_part(*part)).collect()
    }

    fn seq_part(&mut self, part: table::SeqPart) -> Option<SeqPart> {
        Some(match part {
            table::SeqPart::Item(id) => SeqPart::Item(self.term(id)?),
            table::SeqPart::Splice(id) => SeqPart::Splice(self.term(id)?),
        })
    }

    fn node(&mut self, id: table::NodeId) -> Option<Node> {
        let node = self.module.get_node(id)?;

        let operation = match node.operation {
            table::Operation::Invalid => Operation::Invalid,
            table::Operation::Dfg => Operation::Dfg,
            table::Operation::Cfg => Operation::Cfg,
            table::Operation::Block => Operation::Block,
            table::Operation::DefineFunc(symbol) => {
                Operation::DefineFunc(Box::new(self.symbol(*symbol)?))
            }
            table::Operation::DeclareFunc(symbol) => {
                Operation::DeclareFunc(Box::new(self.symbol(*symbol)?))
            }
            table::Operation::Custom(operation) => Operation::Custom(self.term(operation)?),
            table::Operation::DefineAlias(symbol, value) => {
                let symbol = Box::new(self.symbol(*symbol)?);
                let value = self.term(value)?;
                Operation::DefineAlias(symbol, value)
            }
            table::Operation::DeclareAlias(symbol) => {
                Operation::DeclareAlias(Box::new(self.symbol(*symbol)?))
            }
            table::Operation::DeclareConstructor(symbol) => {
                Operation::DeclareConstructor(Box::new(self.symbol(*symbol)?))
            }
            table::Operation::DeclareOperation(symbol) => {
                Operation::DeclareOperation(Box::new(self.symbol(*symbol)?))
            }
            table::Operation::TailLoop => Operation::TailLoop,
            table::Operation::Conditional => Operation::Conditional,
            table::Operation::Import { name, version } => Operation::Import(SymbolIdent {
                name: SymbolName::new(name),
                version: (*version).clone(),
            }),
        };

        let meta = self.term_slice(node.meta)?.into();
        let signature = self.optional_term(node.signature)?;
        let inputs = self.module.view(node.inputs)?;
        let outputs = self.module.view(node.outputs)?;
        let regions = node
            .regions
            .iter()
            .map(|id| self.region(*id))
            .collect::<Option<_>>()?;

        Some(Node {
            operation,
            inputs,
            outputs,
            regions,
            meta,
            signature,
        })
    }

    fn optional_term(&mut self, id: Option<table::TermId>) -> Option<Option<Term>> {
        Some(match id {
            Some(id) => Some(self.term(id)?),
            None => None,
        })
    }

    fn symbol(&mut self, id: table::Symbol<'a>) -> Option<Symbol> {
        let visibility = id.visibility.clone();
        let name = SymbolName::new(id.name);
        let params = id
            .params
            .iter()
            .map(|param| self.param(*param))
            .collect::<Option<_>>()?;
        let constraints = self.term_slice(id.constraints)?.into();
        let signature = self.term(id.signature)?;
        Some(Symbol {
            visibility,
            name,
            version: (*id.version).clone(),
            params,
            constraints,
            signature,
        })
    }

    fn param(&mut self, param: table::Param<'a>) -> Option<Param> {
        let name = VarName::new(param.name);
        let r#type = self.term(param.r#type)?;
        Some(Param { name, r#type })
    }

    fn region(&mut self, id: table::RegionId) -> Option<Region> {
        let region = self.module.get_region(id)?;
        let sources = self.module.view(region.sources)?;
        let targets = self.module.view(region.targets)?;
        let meta = self.term_slice(region.meta)?.into();
        let children = region
            .children
            .iter()
            .map(|id| self.node(*id))
            .collect::<Option<_>>()?;
        let signature = self.optional_term(region.signature)?;

        Some(Region {
            kind: region.kind,
            sources,
            targets,
            children,
            meta,
            signature,
        })
    }
}

macro_rules! impl_cached_view_entrypoint {
    ($source:ty, $target:ty, $method:ident) => {
        impl<'a> View<'a, $source> for $target {
            fn view(module: &'a table::Module<'a>, source: $source) -> Option<Self> {
                AstExport::new(module).$method(source)
            }
        }
    };
}

// Cached export for certain entrypoints; view implementation in cache
impl_cached_view_entrypoint!(table::TermId, Term, term);
impl_cached_view_entrypoint!(table::NodeId, Node, node);
impl_cached_view_entrypoint!(table::RegionId, Region, region);
impl_cached_view_entrypoint!(table::Symbol<'a>, Symbol, symbol);
impl_cached_view_entrypoint!(table::Param<'a>, Param, param);
impl_cached_view_entrypoint!(table::SeqPart, SeqPart, seq_part);

// Uncached export for others; cache does not contain equivalents
impl<'a> View<'a, table::LinkIndex> for LinkName {
    fn view(_module: &'a table::Module<'a>, index: table::LinkIndex) -> Option<Self> {
        Some(LinkName::new_index(index))
    }
}

impl<'a> View<'a, table::VarId> for VarName {
    fn view(module: &'a table::Module<'a>, id: table::VarId) -> Option<Self> {
        let node = module.get_node(id.0)?;

        let symbol = match node.operation {
            table::Operation::DefineFunc(symbol) => symbol,
            table::Operation::DeclareFunc(symbol) => symbol,
            table::Operation::DefineAlias(symbol, _) => symbol,
            table::Operation::DeclareAlias(symbol) => symbol,
            table::Operation::DeclareConstructor(symbol) => symbol,
            table::Operation::DeclareOperation(symbol) => symbol,
            _ => return None,
        };

        let param = &symbol.params[id.1 as usize];
        Some(Self(param.name.into()))
    }
}

impl<'a> View<'a, table::NodeId> for SymbolName {
    fn view(module: &'a table::Module<'a>, id: table::NodeId) -> Option<Self> {
        let node = module.get_node(id)?;
        let name = node.operation.symbol()?;
        Some(Self(name.into()))
    }
}

impl<'a> View<'a, table::NodeId> for SymbolIdent {
    fn view(module: &'a table::Module<'a>, id: table::NodeId) -> Option<Self> {
        let node = module.get_node(id)?;
        let name = node.operation.symbol()?;
        Some(Self {
            name: SymbolName(name.into()),
            version: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v0::Literal;

    #[test]
    fn shares_terms_across_nodes_and_regions() {
        let ast = {
            let mut module = table::Module::default();
            let literal = module.insert_term(table::Term::Literal(Literal::Nat(42)));
            let parts = [table::SeqPart::Item(literal)];
            let shared = module.insert_term(table::Term::List(&parts));
            let node = module.insert_node(table::Node {
                operation: table::Operation::Custom(shared),
                signature: Some(shared),
                ..Default::default()
            });
            let children = [node];
            let meta = [shared, shared];
            module.root = module.insert_region(table::Region {
                children: &children,
                meta: &meta,
                ..Default::default()
            });
            module.as_ast().unwrap()
        };
        let Term::List(first) = &ast.root.meta[0] else {
            panic!("expected list");
        };
        let Term::List(second) = &ast.root.meta[1] else {
            panic!("expected list");
        };
        let Term::List(signature) = ast.root.children[0].signature.as_ref().unwrap() else {
            panic!("expected list");
        };
        let Operation::Custom(Term::List(operation)) = &ast.root.children[0].operation else {
            panic!("expected custom list operation");
        };
        assert!(Arc::ptr_eq(first, second));
        assert!(Arc::ptr_eq(first, signature));
        assert!(Arc::ptr_eq(first, operation));
        assert_eq!(
            first.as_ref(),
            &[SeqPart::Item(Term::Literal(Literal::Nat(42)))]
        );
    }

    #[test]
    fn preserves_wildcard_sentinel() {
        let mut module = table::Module::default();
        let sentinel = table::TermId::default();
        assert_eq!(module.view(sentinel), Some(Term::Wildcard));

        let parts = [table::SeqPart::Item(sentinel)];
        let list = module.insert_term(table::Term::List(&parts));
        assert_eq!(
            AstExport::new(&module).term(list),
            Some(Term::List(Arc::from([SeqPart::Item(Term::Wildcard)])))
        );
    }

    #[test]
    fn rejects_cyclic_and_out_of_bounds_terms() {
        let mut module = table::Module::default();
        let parts = [table::SeqPart::Item(table::TermId(0))];
        let cycle = module.insert_term(table::Term::List(&parts));
        let valid = module.insert_term(table::Term::Wildcard);
        let mut context = AstExport::new(&module);

        assert!(context.term(cycle).is_none());
        assert!(context.term(cycle).is_none());
        assert!(context.term(table::TermId(2)).is_none());
        assert_eq!(context.term(valid), Some(Term::Wildcard));
    }
}
