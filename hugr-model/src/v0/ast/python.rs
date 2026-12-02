use std::str::FromStr as _;
use std::sync::Arc;

use crate::v0::Visibility;

use super::{
    Module, Node, Operation, Package, Param, Region, SeqPart, Symbol, SymbolIdent, SymbolName, Term,
};
use pyo3::{
    PyAny,
    exceptions::PyTypeError,
    types::{PyAnyMethods, PyStringMethods as _, PyTypeMethods as _},
};

mod context;
pub use context::PythonContext;

/// Convert a Python semver value to the AST's compact `major.minor.patch` version.
///
/// The model format stores extension versions without prerelease or build metadata,
/// so the Python boundary only reads the numeric components from `semver.Version`.
fn extract_python_version(
    version: pyo3::Bound<'_, PyAny>,
) -> pyo3::PyResult<Option<semver::Version>> {
    if version.is_none() {
        return Ok(None);
    }

    let major = version.getattr("major")?.extract()?;
    let minor = version.getattr("minor")?.extract()?;
    let patch = version.getattr("patch")?.extract()?;
    Ok(Some(semver::Version::new(major, minor, patch)))
}

/// Convert an AST extension version to the Python model's `semver.Version` value.
///
/// Keeping the Python side typed as `Version | None` avoids losing information
/// when a model package is round-tripped through the Python bindings.
fn version_into_python<'py>(
    version: Option<&semver::Version>,
    py: pyo3::Python<'py>,
) -> pyo3::PyResult<Option<pyo3::Bound<'py, PyAny>>> {
    version
        .map(|version| {
            py.import("semver")?
                .getattr("Version")?
                .call_method1("parse", (version.to_string(),))
        })
        .transpose()
}

impl<'py> pyo3::FromPyObject<'_, 'py> for SymbolIdent {
    type Error = pyo3::PyErr;

    fn extract(ob: pyo3::Borrowed<'_, 'py, PyAny>) -> pyo3::PyResult<Self> {
        let name: String = ob.extract()?;
        match Self::from_str(&name) {
            Ok(symbol) => Ok(symbol),
            _ => Ok(SymbolIdent {
                name: SymbolName::new(name),
                version: None,
            }),
        }
    }
}

impl<'py> pyo3::IntoPyObject<'py> for &SymbolIdent {
    // The Python model still represents term application targets as strings, so
    // preserve the `name@version` text spelling at this boundary.
    type Target = pyo3::types::PyString;
    type Output = pyo3::Bound<'py, Self::Target>;
    type Error = pyo3::PyErr;

    fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
        let symbol = match &self.version {
            Some(version) => format!("{}@{}", self.name.as_ref(), version),
            None => self.name.as_ref().to_string(),
        };
        Ok(symbol.into_pyobject(py)?)
    }
}

impl<'py> pyo3::FromPyObject<'_, 'py> for Term {
    type Error = pyo3::PyErr;

    fn extract(term: pyo3::Borrowed<'_, 'py, PyAny>) -> pyo3::PyResult<Self> {
        let name = term.get_type().name()?;

        Ok(match name.to_cow()?.as_ref() {
            "Wildcard" => Self::Wildcard,
            "Var" => {
                let name = term.getattr("name")?.extract()?;
                Self::Var(name)
            }
            "Apply" => {
                let symbol = term.getattr("symbol")?.extract()?;
                let args: Vec<_> = term.getattr("args")?.extract()?;
                Self::Apply(symbol, args.into())
            }
            "List" => {
                let parts: Vec<_> = term.getattr("parts")?.extract()?;
                Self::List(parts.into())
            }
            "Tuple" => {
                let parts: Vec<_> = term.getattr("parts")?.extract()?;
                Self::Tuple(parts.into())
            }
            "Literal" => {
                let literal = term.getattr("value")?.extract()?;
                Self::Literal(literal)
            }
            "Func" => {
                let region = term.getattr("region")?.extract()?;
                Self::Func(Arc::new(region))
            }
            _ => {
                return Err(PyTypeError::new_err(format!(
                    "Unknown Term type: {}.",
                    name.to_cow()?
                )));
            }
        })
    }
}

impl<'py> pyo3::IntoPyObject<'py> for &Term {
    type Target = pyo3::PyAny;
    type Output = pyo3::Bound<'py, Self::Target>;
    type Error = pyo3::PyErr;

    fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
        PythonContext::new(py)?.term(self)
    }
}

impl<'py> pyo3::FromPyObject<'_, 'py> for SeqPart {
    type Error = pyo3::PyErr;

    fn extract(part: pyo3::Borrowed<'_, 'py, PyAny>) -> pyo3::PyResult<Self> {
        let name = part.get_type().name()?;

        if name.to_cow()?.as_ref() == "Splice" {
            let term = part.getattr("seq")?.extract()?;
            Ok(Self::Splice(term))
        } else {
            let term = part.extract()?;
            Ok(Self::Item(term))
        }
    }
}

impl<'py> pyo3::IntoPyObject<'py> for &SeqPart {
    type Target = pyo3::PyAny;
    type Output = pyo3::Bound<'py, Self::Target>;
    type Error = pyo3::PyErr;

    fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
        PythonContext::new(py)?.seq_part(self)
    }
}

impl<'py> pyo3::FromPyObject<'_, 'py> for Param {
    type Error = pyo3::PyErr;

    fn extract(symbol: pyo3::Borrowed<'_, 'py, PyAny>) -> pyo3::PyResult<Self> {
        let name = symbol.getattr("name")?.extract()?;
        let r#type = symbol.getattr("type")?.extract()?;
        Ok(Self { name, r#type })
    }
}

impl<'py> pyo3::IntoPyObject<'py> for &Param {
    type Target = pyo3::PyAny;
    type Output = pyo3::Bound<'py, Self::Target>;
    type Error = pyo3::PyErr;

    fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
        PythonContext::new(py)?.param(self)
    }
}

impl<'py> pyo3::FromPyObject<'_, 'py> for Visibility {
    type Error = pyo3::PyErr;

    fn extract(ob: pyo3::Borrowed<'_, 'py, PyAny>) -> pyo3::PyResult<Self> {
        match ob.str()?.to_cow()?.as_ref() {
            "Public" => Ok(Visibility::Public),
            "Private" => Ok(Visibility::Private),
            s => Err(PyTypeError::new_err(format!(
                "Expected \"Public\" or \"Private\", got {s}",
            ))),
        }
    }
}

impl<'py> pyo3::IntoPyObject<'py> for &Visibility {
    type Target = pyo3::types::PyAny;
    type Output = pyo3::Bound<'py, Self::Target>;
    type Error = pyo3::PyErr;

    fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
        let s = match self {
            Visibility::Private => "Private",
            Visibility::Public => "Public",
        };
        Ok(pyo3::types::PyString::new(py, s).into_any())
    }
}

impl<'py> pyo3::FromPyObject<'_, 'py> for Symbol {
    type Error = pyo3::PyErr;

    fn extract(symbol: pyo3::Borrowed<'_, 'py, PyAny>) -> pyo3::PyResult<Self> {
        let name = symbol.getattr("name")?.extract()?;
        let version = extract_python_version(symbol.getattr("version")?)?;
        let params: Vec<_> = symbol.getattr("params")?.extract()?;
        let visibility = symbol.getattr("visibility")?.extract()?;
        let constraints: Vec<_> = symbol.getattr("constraints")?.extract()?;
        let signature = symbol.getattr("signature")?.extract()?;
        Ok(Self {
            visibility,
            name,
            version,
            signature,
            params: params.into(),
            constraints: constraints.into(),
        })
    }
}

impl<'py> pyo3::IntoPyObject<'py> for &Symbol {
    type Target = pyo3::PyAny;
    type Output = pyo3::Bound<'py, Self::Target>;
    type Error = pyo3::PyErr;

    fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
        PythonContext::new(py)?.symbol(self)
    }
}

impl<'py> pyo3::FromPyObject<'_, 'py> for Node {
    type Error = pyo3::PyErr;

    fn extract(node: pyo3::Borrowed<'_, 'py, PyAny>) -> pyo3::PyResult<Self> {
        let operation = node.getattr("operation")?.extract()?;
        let inputs: Vec<_> = node.getattr("inputs")?.extract()?;
        let outputs: Vec<_> = node.getattr("outputs")?.extract()?;
        let regions: Vec<_> = node.getattr("regions")?.extract()?;
        let meta: Vec<_> = node.getattr("meta")?.extract()?;
        let signature = node.getattr("signature")?.extract()?;

        Ok(Self {
            operation,
            inputs: inputs.into(),
            outputs: outputs.into(),
            regions: regions.into(),
            meta: meta.into(),
            signature,
        })
    }
}

impl<'py> pyo3::IntoPyObject<'py> for &Node {
    type Target = pyo3::PyAny;
    type Output = pyo3::Bound<'py, Self::Target>;
    type Error = pyo3::PyErr;

    fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
        PythonContext::new(py)?.node(self)
    }
}

impl<'py> pyo3::FromPyObject<'_, 'py> for Operation {
    type Error = pyo3::PyErr;

    fn extract(op: pyo3::Borrowed<'_, 'py, PyAny>) -> pyo3::PyResult<Self> {
        let name = op.get_type().name()?;

        Ok(match name.to_cow()?.as_ref() {
            "InvalidOp" => Self::Invalid,
            "Dfg" => Self::Dfg,
            "Cfg" => Self::Cfg,
            "Block" => Self::Block,
            "DefineFunc" => {
                let symbol = op.getattr("symbol")?.extract()?;
                Self::DefineFunc(Box::new(symbol))
            }
            "DeclareFunc" => {
                let symbol = op.getattr("symbol")?.extract()?;
                Self::DeclareFunc(Box::new(symbol))
            }
            "DeclareConstructor" => {
                let symbol = op.getattr("symbol")?.extract()?;
                Self::DeclareConstructor(Box::new(symbol))
            }
            "DeclareOperation" => {
                let symbol = op.getattr("symbol")?.extract()?;
                Self::DeclareOperation(Box::new(symbol))
            }
            "DeclareAlias" => {
                let symbol = op.getattr("symbol")?.extract()?;
                Self::DeclareAlias(Box::new(symbol))
            }
            "DefineAlias" => {
                let symbol = op.getattr("symbol")?.extract()?;
                let value = op.getattr("value")?.extract()?;
                Self::DefineAlias(Box::new(symbol), value)
            }
            "TailLoop" => Self::TailLoop,
            "Conditional" => Self::Conditional,
            "Import" => {
                let mut name: SymbolIdent = op.getattr("name")?.extract()?;
                if let Some(version) = extract_python_version(op.getattr("version")?)? {
                    if name
                        .version
                        .as_ref()
                        .is_some_and(|existing| existing != &version)
                    {
                        return Err(PyTypeError::new_err(
                            "Import name and version fields specify different versions.",
                        ));
                    }
                    name.version = Some(version);
                }
                Self::Import(name)
            }
            "CustomOp" => {
                let operation = op.getattr("operation")?.extract()?;
                Self::Custom(operation)
            }
            _ => return Err(PyTypeError::new_err("Unknown Operation type.")),
        })
    }
}

impl<'py> pyo3::IntoPyObject<'py> for &Operation {
    type Target = pyo3::PyAny;
    type Output = pyo3::Bound<'py, Self::Target>;
    type Error = pyo3::PyErr;

    fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
        PythonContext::new(py)?.operation(self)
    }
}

impl<'py> pyo3::FromPyObject<'_, 'py> for Region {
    type Error = pyo3::PyErr;

    fn extract(region: pyo3::Borrowed<'_, 'py, PyAny>) -> pyo3::PyResult<Self> {
        let kind = region.getattr("kind")?.extract()?;
        let sources: Vec<_> = region.getattr("sources")?.extract()?;
        let targets: Vec<_> = region.getattr("targets")?.extract()?;
        let children: Vec<_> = region.getattr("children")?.extract()?;
        let meta: Vec<_> = region.getattr("meta")?.extract()?;
        let signature = region.getattr("signature")?.extract()?;

        Ok(Self {
            kind,
            sources: sources.into(),
            targets: targets.into(),
            children: children.into(),
            meta: meta.into(),
            signature,
        })
    }
}

impl<'py> pyo3::IntoPyObject<'py> for &Region {
    type Target = pyo3::PyAny;
    type Output = pyo3::Bound<'py, Self::Target>;
    type Error = pyo3::PyErr;

    fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
        PythonContext::new(py)?.region(self)
    }
}

impl<'py> pyo3::FromPyObject<'_, 'py> for Module {
    type Error = pyo3::PyErr;

    fn extract(module: pyo3::Borrowed<'_, 'py, PyAny>) -> pyo3::PyResult<Self> {
        let root = module.getattr("root")?.extract()?;
        Ok(Self { root })
    }
}

impl<'py> pyo3::IntoPyObject<'py> for &Module {
    type Target = pyo3::PyAny;
    type Output = pyo3::Bound<'py, Self::Target>;
    type Error = pyo3::PyErr;

    fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
        PythonContext::new(py)?.module(self)
    }
}

impl<'py> pyo3::FromPyObject<'_, 'py> for Package {
    type Error = pyo3::PyErr;

    fn extract(package: pyo3::Borrowed<'_, 'py, PyAny>) -> pyo3::PyResult<Self> {
        let modules = package.getattr("modules")?.extract()?;
        Ok(Self { modules })
    }
}

impl<'py> pyo3::IntoPyObject<'py> for &Package {
    type Target = pyo3::PyAny;
    type Output = pyo3::Bound<'py, Self::Target>;
    type Error = pyo3::PyErr;

    fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
        PythonContext::new(py)?.package(self)
    }
}

macro_rules! impl_into_pyobject_owned {
    ($ident:ty) => {
        impl<'py> pyo3::IntoPyObject<'py> for $ident {
            type Target = pyo3::PyAny;
            type Output = pyo3::Bound<'py, Self::Target>;
            type Error = pyo3::PyErr;

            fn into_pyobject(self, py: pyo3::Python<'py>) -> Result<Self::Output, Self::Error> {
                (&self).into_pyobject(py)
            }
        }
    };
}

impl_into_pyobject_owned!(Term);
impl_into_pyobject_owned!(SeqPart);
impl_into_pyobject_owned!(Param);
impl_into_pyobject_owned!(Symbol);
impl_into_pyobject_owned!(Module);
impl_into_pyobject_owned!(Package);
impl_into_pyobject_owned!(Node);
impl_into_pyobject_owned!(Visibility);
impl_into_pyobject_owned!(Region);
impl_into_pyobject_owned!(Operation);
