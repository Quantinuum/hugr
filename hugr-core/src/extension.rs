//! Extension framework for user-defined operations and types.
//!
// TODO: YAML declaration and parsing. This should be similar to a plugin
// system (outside the `types` module), which also parses nested [`OpDef`]s.
//!
//!
//! # Example
//!
//! By default HUGR does not include any quantum operations, but it is possible to define
//! them in an extension and then use them in a HUGR.
//! Here we show how to define a custom quantum extension, and how to use it to build a HUGR for a simple quantum circuit.
//! ```
//! use hugr::builder::{BuildError, DFGBuilder, Dataflow, DataflowHugr, inout_sig};
//! // The prelude includes basic types like `bool`, `usize_t` and a `qubit` type.
//! use hugr::extension::prelude::{bool_t, qb_t};
//! use hugr::envelope::EnvelopeConfig;
//! use hugr::hugr::Hugr;
//!
//! // By default, no gateset is defined. This module provides Hadamard and CX gates.
//! mod mini_quantum_extension {
//!     use hugr::{
//!         extension::{
//!             prelude::{bool_t, qb_t},
//!             ExtensionId, Version,
//!         },
//!         ops::{ExtensionOp, OpName},
//!         types::{FuncValueType, PolyFuncTypeRV},
//!         Extension,
//!     };
//!
//!     use std::sync::{Arc, LazyLock};
//!
//!     fn one_qb_func() -> PolyFuncTypeRV {
//!         FuncValueType::new_endo(vec![qb_t()]).into()
//!     }
//!
//!     fn two_qb_func() -> PolyFuncTypeRV {
//!         FuncValueType::new_endo(vec![qb_t(), qb_t()]).into()
//!     }
//!     /// The extension identifier.
//!     pub const EXTENSION_ID: ExtensionId = ExtensionId::new_unchecked("mini.quantum");
//!     pub const VERSION: Version = Version::new(0, 1, 0);
//!     fn extension() -> Arc<Extension> {
//!         Extension::new_arc(EXTENSION_ID, VERSION, |ext, extension_ref| {
//!             ext.add_op(OpName::new_inline("H"), "Hadamard".into(), one_qb_func(), extension_ref)
//!                 .unwrap();
//!
//!             ext.add_op(OpName::new_inline("CX"), "CX".into(), two_qb_func(), extension_ref)
//!                 .unwrap();
//!
//!             ext.add_op(
//!                 OpName::new_inline("Measure"),
//!                 "Measure a qubit, returning the qubit and the measurement result.".into(),
//!                 FuncValueType::new(vec![qb_t()], vec![qb_t(), bool_t()]),
//!                 extension_ref,
//!             )
//!             .unwrap();
//!         })
//!     }
//!
//!     /// Quantum extension definition.
//!     pub static EXTENSION: LazyLock<Arc<Extension>> = LazyLock::new(extension);
//!
//!     fn get_gate(gate_name: impl Into<OpName>) -> ExtensionOp {
//!         EXTENSION
//!             .instantiate_extension_op(&gate_name.into(), [])
//!             .unwrap()
//!             .into()
//!     }
//!     pub fn h_gate() -> ExtensionOp {
//!         get_gate("H")
//!     }
//!
//!     pub fn cx_gate() -> ExtensionOp {
//!         get_gate("CX")
//!     }
//!
//!     pub fn measure() -> ExtensionOp {
//!         get_gate("Measure")
//!     }
//! }
//!
//! use mini_quantum_extension::{cx_gate, h_gate, measure};
//!
//! //      ┌───┐
//! // q_0: ┤ H ├──■─────
//! //      ├───┤┌─┴─┐┌─┐
//! // q_1: ┤ H ├┤ X ├┤M├
//! //      └───┘└───┘└╥┘
//! // c:              ╚═
//! fn make_dfg_hugr() -> Result<Hugr, BuildError> {
//!     let mut dfg_builder = DFGBuilder::new(inout_sig(
//!         vec![qb_t(), qb_t()],
//!         vec![qb_t(), qb_t(), bool_t()],
//!     ))?;
//!     let [wire0, wire1] = dfg_builder.input_wires_arr();
//!     let h0 = dfg_builder.add_dataflow_op(h_gate(), vec![wire0])?;
//!     let h1 = dfg_builder.add_dataflow_op(h_gate(), vec![wire1])?;
//!     let cx = dfg_builder.add_dataflow_op(cx_gate(), h0.outputs().chain(h1.outputs()))?;
//!     let measure = dfg_builder.add_dataflow_op(measure(), cx.outputs().last())?;
//!     dfg_builder.finish_hugr_with_outputs(cx.outputs().take(1).chain(measure.outputs()))
//! }
//!
//! let h: Hugr = make_dfg_hugr().unwrap();
//! // Serialize the hugr to obtain a printable representation
//! let serialized = h.store_str(EnvelopeConfig::text()).unwrap();
//! println!("{}", serialized);
//! ```

use itertools::Itertools;
use resolution::{ExtensionResolutionError, WeakExtensionRegistry};
pub use semver::Version;
use semver::{Comparator, Op as SemverOp};
use serde::{Deserialize, Deserializer, Serialize};
use std::cell::UnsafeCell;
use std::collections::{BTreeMap, BTreeSet};
use std::collections::{HashMap, btree_map};
use std::fmt::Debug;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, OnceLock, Weak};
use std::{io, mem};

use derive_more::Display;
use thiserror::Error;

use crate::extension::resolution::ExtensionCollectionError;
use crate::hugr::IdentList;
use crate::ops::custom::{ExtensionOp, OpaqueOp};
use crate::ops::{OpName, OpNameRef};
use crate::types::type_param::{TermKindError, TypeArg, TypeParam};
use crate::types::{CustomType, SumType, Term, TypeBound, TypeName};
use crate::types::{Signature, TypeNameRef};

mod const_fold;
mod op_def;
pub mod prelude;
pub mod resolution;
pub mod simple_op;
mod type_def;

pub use const_fold::{ConstFold, ConstFoldResult, Folder, fold_out_row};
pub use op_def::{
    CustomSignatureFunc, CustomValidator, LowerFunc, OpDef, SignatureFromArgs, SignatureFunc,
    ValidateJustArgs, ValidateTypeArgs, deserialize_lower_funcs,
};
pub use prelude::{PRELUDE, PRELUDE_REGISTRY};
pub use type_def::{TypeDef, TypeDefBound};

#[cfg(feature = "declarative")]
pub mod declarative;

/// Extension Registries store extensions to be looked up e.g. during validation.
#[derive(Debug, Display, Default)]
#[display("ExtensionRegistry[{}]", exts.keys().join(", "))]
pub struct ExtensionRegistry {
    /// The extensions in the registry.
    exts: BTreeMap<ExtensionId, ExtensionVersions>,
    /// A flag indicating whether the current set of extensions has been
    /// validated.
    ///
    /// This is used to avoid re-validating the extensions every time the
    /// registry is validated, and is set to `false` whenever a new extension is
    /// added.
    valid: AtomicBool,
}

impl PartialEq for ExtensionRegistry {
    fn eq(&self, other: &Self) -> bool {
        self.exts == other.exts
    }
}

impl Clone for ExtensionRegistry {
    fn clone(&self) -> Self {
        Self {
            // Of course this just copies `Arc`s, not Extensions.
            exts: self.exts.clone(),
            valid: self.valid.load(Ordering::Relaxed).into(),
        }
    }
}

/// Retained versions for one extension id.
///
/// The registry keeps at most one extension per semver-compatible group: when a
/// newer compatible version is registered, it replaces the older compatible
/// definition. Incompatible versions are retained side by side so older HUGRs can
/// still resolve against the appropriate definition.
#[derive(Debug, Clone, PartialEq)]
pub struct ExtensionVersions {
    id: ExtensionId,
    versions: BTreeMap<Version, Arc<Extension>>,
}

impl ExtensionVersions {
    /// Create a version collection containing one extension.
    pub fn new(extension: Arc<Extension>) -> Self {
        let id = extension.name().clone();
        let versions = [(extension.version().clone(), extension)].into();
        Self { id, versions }
    }

    /// The extension id shared by all versions in this collection.
    #[must_use]
    pub fn id(&self) -> &ExtensionId {
        &self.id
    }

    /// Return the latest retained extension version.
    #[must_use]
    pub fn latest(&self) -> &Arc<Extension> {
        self.versions
            .last_key_value()
            .expect("ExtensionVersions always contains at least one extension")
            .1
    }

    /// Return the exact retained extension version, if available.
    #[must_use]
    pub fn exact(&self, version: &Version) -> Option<&Arc<Extension>> {
        self.versions.get(version)
    }

    /// Return the highest retained extension compatible with `requested`, if any.
    #[must_use]
    pub fn get_compatible(&self, requested: &Version) -> Option<&Arc<Extension>> {
        let (version, extension) = self.versions.range(requested..).next()?;
        semver_compatible(version, requested).then_some(extension)
    }

    /// Return the extension that should satisfy an optional serialized version.
    ///
    /// If `requested` is `Some(version)`, returns the highest retained
    /// extension compatible with `version`. If `requested` is `None`, returns
    /// the latest retained extension.
    ///
    /// This is used when deserializing older HUGRs that may not have a version
    /// specified for their extensions.
    #[must_use]
    pub(crate) fn get_req(&self, requested: Option<&Version>) -> Option<&Arc<Extension>> {
        match requested {
            Some(version) => self.exact(version).or_else(|| self.get_compatible(version)),
            None => Some(self.latest()),
        }
    }

    /// Register an extension version and report what happened.
    ///
    /// If we already have a compatible version, the extension with the higher
    /// version is kept. If versions match exactly, the new extension replaces
    /// the existing entry.
    ///
    /// Panics if the extension id does not match the collection's id.
    pub fn register(&mut self, extension: Arc<Extension>) -> ExtensionRegisterResult {
        self.register_internal(extension, true)
    }

    /// Register an extension version and report what happened.
    ///
    /// If we already have a compatible version, the extension with the higher
    /// version is kept. If versions match exactly, the old extension is kept.
    ///
    /// Panics if the extension id does not match the collection's id.
    pub fn register_if_new(&mut self, extension: Arc<Extension>) -> ExtensionRegisterResult {
        self.register_internal(extension, false)
    }

    /// Register an extension version and report what happened.
    fn register_internal(
        &mut self,
        extension: Arc<Extension>,
        replace_exact_match: bool,
    ) -> ExtensionRegisterResult {
        assert_eq!(
            extension.name(),
            &self.id,
            "extension id does not match ExtensionVersions id"
        );

        let new_version = extension.version().clone();
        let current_version = self.compatible_registered_version(&new_version);

        let Some(current_version) = current_version else {
            self.versions.insert(new_version, extension);
            return ExtensionRegisterResult::Inserted;
        };

        if (current_version > new_version)
            || (current_version == new_version && !replace_exact_match)
        {
            return ExtensionRegisterResult::KeptExisting {
                version: current_version,
            };
        }

        self.versions.remove(&current_version);
        let replaced = current_version < new_version;
        self.versions.insert(new_version, extension);
        if replaced {
            ExtensionRegisterResult::Replaced {
                version: current_version,
            }
        } else {
            ExtensionRegisterResult::ReplacedExact
        }
    }

    /// Returns a registered version that is in the same semver-compatibility group as the requested version, if any.
    ///
    /// The registry keeps at most one extension per semver-compatible group: when a
    /// newer compatible version is registered, it replaces the older compatible
    /// definition. Incompatible versions are retained side by side so older HUGRs can
    /// still resolve against the appropriate definition.
    fn compatible_registered_version(&self, version: &Version) -> Option<Version> {
        if let Some((candidate, _)) = self.versions.range(..=version).next_back()
            && semver_compatible(version, candidate)
        {
            return Some(candidate.clone());
        }
        self.versions
            .range(version..)
            .next()
            .filter(|(candidate, _)| semver_compatible(candidate, version))
            .map(|(candidate, _)| candidate.clone())
    }

    /// Return every retained version, in ascending version order.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &Arc<Extension>> {
        self.versions.values()
    }

    /// Return the retained version numbers, in ascending order.
    pub fn versions(&self) -> impl DoubleEndedIterator<Item = &Version> {
        self.versions.keys()
    }

    /// Return the number of retained versions.
    #[must_use]
    pub fn len(&self) -> usize {
        self.versions.len()
    }

    /// Returns `true` if there are no retained versions.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.versions.is_empty()
    }
}

/// The result of registering an extension.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExtensionRegisterResult {
    /// A new incompatible version group was inserted.
    Inserted,
    /// An older compatible version was replaced by this extension.
    Replaced {
        /// The replaced version.
        version: Version,
    },
    /// An exact version entry was replaced.
    ReplacedExact,
    /// An equal or newer compatible version was kept.
    KeptExisting {
        /// The version that was kept.
        version: Version,
    },
}

/// Returns `true` if `candidate` is semver-compatible with `requested`.
///
/// That is, `candidate` is the same or a newer version than `requested`, without
/// breaking changes according to semver rules.
pub(crate) fn semver_compatible(candidate: &Version, requested: &Version) -> bool {
    Comparator {
        op: SemverOp::Caret,
        major: requested.major,
        minor: Some(requested.minor),
        patch: Some(requested.patch),
        pre: requested.pre.clone(),
    }
    .matches(candidate)
}

impl ExtensionRegistry {
    /// Create an extension registry from the supplied extensions.
    ///
    /// Extensions are added in iteration order using [`Self::register`].
    /// The highest version in each semver-compatible group is kept, along with
    /// any incompatible versions. For an exact version match, the last definition
    /// replaces the earlier one.
    ///
    /// Use [`Self::default`] to create an empty registry.
    ///
    /// ```
    /// use std::sync::Arc;
    /// use hugr_core::extension::{Extension, ExtensionId, ExtensionRegistry, Version};
    ///
    /// let id = ExtensionId::new_unchecked("example");
    /// let older = Arc::new(Extension::new(id.clone(), Version::new(1, 0, 0)));
    /// let newer = Arc::new(Extension::new(id.clone(), Version::new(1, 1, 0)));
    /// let incompatible = Arc::new(Extension::new(id, Version::new(2, 0, 0)));
    /// let registry = ExtensionRegistry::new([older, newer, incompatible]);
    /// assert_eq!(registry.len(), 1);
    /// assert_eq!(registry.len_all_versions(), 2);
    /// assert_eq!(
    ///     registry.get("example").unwrap().version(),
    ///     &Version::new(2, 0, 0),
    /// );
    /// assert_eq!(
    ///     registry
    ///         .get_compatible("example", &Version::new(1, 0, 0))
    ///         .unwrap()
    ///         .version(),
    ///     &Version::new(1, 1, 0),
    /// );
    /// ```
    pub fn new(extensions: impl IntoIterator<Item = Arc<Extension>>) -> Self {
        let mut res = Self::default();
        for ext in extensions {
            res.register(ext);
        }
        res
    }

    /// Load an `ExtensionRegistry` serialized as json.
    ///
    /// After deserialization, updates all the internal `Weak<Extension>`
    /// references to point to the newly created [`Arc`]s in the registry,
    /// or extensions in the `other_extensions` parameter.
    pub fn load_json(
        reader: impl io::Read,
        other_extensions: &ExtensionRegistry,
    ) -> Result<Self, ExtensionRegistryLoadError> {
        let encoded_extensions: Vec<Box<serde_json::value::RawValue>> =
            serde_json::from_reader(reader)?;
        let extensions = encoded_extensions
            .into_iter()
            .map(|raw| Extension::from_raw_json(&raw))
            .collect::<serde_json::Result<Vec<_>>>()?;
        // After deserialization, we need to update all the internal
        // `Weak<Extension>` references.
        Ok(ExtensionRegistry::new_with_extension_resolution(
            extensions,
            &other_extensions.into(),
        )?)
    }

    /// Write the registry as a JSON array of individually cached extensions.
    pub(crate) fn write_json(&self, mut writer: impl io::Write) -> serde_json::Result<()> {
        writer.write_all(b"[").map_err(serde_json::Error::io)?;
        for (index, extension) in self.iter_all().enumerate() {
            if index > 0 {
                writer.write_all(b",").map_err(serde_json::Error::io)?;
            }
            extension.write_json(&mut writer)?;
        }
        writer.write_all(b"]").map_err(serde_json::Error::io)
    }

    /// Gets the latest retained Extension with the given name.
    pub fn get(&self, name: &str) -> Option<&Arc<Extension>> {
        self.exts.get(name).map(ExtensionVersions::latest)
    }

    /// Gets the exact Extension version with the given name.
    pub fn get_exact(&self, name: &str, version: &Version) -> Option<&Arc<Extension>> {
        self.exts.get(name).and_then(|ext| ext.exact(version))
    }

    /// Gets the highest Extension version compatible with `version`.
    pub fn get_compatible(&self, name: &str, version: &Version) -> Option<&Arc<Extension>> {
        self.exts
            .get(name)
            .and_then(|ext| ext.get_compatible(version))
    }

    /// Gets the Extension matching an optional serialized version requirement.
    ///
    /// Returns an exact or newer semver-compatible version when `version` is
    /// `Some`, or the latest retained version when it is `None`.
    pub fn get_req(&self, name: &str, version: Option<&Version>) -> Option<&Arc<Extension>> {
        self.exts.get(name).and_then(|ext| ext.get_req(version))
    }

    /// Gets retained versions for the given extension name.
    pub fn versions(&self, name: &str) -> Option<&ExtensionVersions> {
        self.exts.get(name)
    }

    /// Returns `true` if the registry contains an extension with the given name.
    pub fn contains(&self, name: &str) -> bool {
        self.exts.contains_key(name)
    }

    /// Validate the set of extensions.
    pub fn validate(&self) -> Result<(), ExtensionRegistryError> {
        if self.valid.load(Ordering::Relaxed) {
            return Ok(());
        }
        for ext in self.iter_all() {
            ext.validate()
                .map_err(|e| ExtensionRegistryError::InvalidSignature(ext.name().clone(), e))?;
        }
        self.valid.store(true, Ordering::Relaxed);
        Ok(())
    }

    /// Registers a new extension to the registry.
    ///
    /// If we already have a compatible version, the extension with the higher
    /// version is kept. If versions match exactly, the new extension replaces
    /// the existing entry.
    ///
    pub fn register(&mut self, extension: impl Into<Arc<Extension>>) -> ExtensionRegisterResult {
        self.register_internal(extension.into(), true)
    }

    /// Registers a new extension to the registry, and report what happened.
    ///
    /// If we already have a compatible version, the extension with the higher
    /// version is kept. If versions match exactly, the old extension is kept.
    ///
    pub fn register_if_new(
        &mut self,
        extension: impl Into<Arc<Extension>>,
    ) -> ExtensionRegisterResult {
        self.register_internal(extension.into(), false)
    }

    /// Registers a new extension to the registry, and report what happened.
    fn register_internal(
        &mut self,
        extension: impl Into<Arc<Extension>>,
        replace_exact_match: bool,
    ) -> ExtensionRegisterResult {
        use btree_map::Entry::*;
        let extension = extension.into();
        let result = match self.exts.entry(extension.name().clone()) {
            Occupied(mut prev) => prev
                .get_mut()
                .register_internal(extension, replace_exact_match),
            Vacant(ve) => {
                ve.insert(ExtensionVersions::new(extension));
                ExtensionRegisterResult::Inserted
            }
        };
        // Clear the valid flag so that the registry is re-validated.
        self.valid.store(false, Ordering::Relaxed);
        result
    }

    /// Returns the number of distinct extension ids in the registry.
    ///
    /// Use [`Self::len_all_versions`] to count all retained versions.
    pub fn len(&self) -> usize {
        self.exts.len()
    }

    /// Returns the number of retained extension versions in the registry.
    pub fn len_all_versions(&self) -> usize {
        self.exts.values().map(ExtensionVersions::len).sum()
    }

    /// Returns `true` if the registry contains no extensions.
    pub fn is_empty(&self) -> bool {
        self.exts.is_empty()
    }

    /// Returns an iterator over the extensions in the registry.
    ///
    /// For each extension id, it yields the set of non-compatible versions retained for it.
    pub fn iter(&self) -> impl Iterator<Item = &ExtensionVersions> {
        self.exts.values()
    }

    /// Returns an iterator over every retained extension version in the registry.
    pub fn iter_all(&self) -> impl Iterator<Item = &Arc<Extension>> {
        self.exts.values().flat_map(ExtensionVersions::iter)
    }

    /// Returns an iterator over the extensions ids in the registry.
    pub fn ids(&self) -> impl Iterator<Item = &ExtensionId> {
        self.exts.keys()
    }

    /// Delete an extension from the registry and return the [`ExtensionVersions`] sets if it was present.
    pub fn remove_extension(&mut self, name: &ExtensionId) -> Option<ExtensionVersions> {
        // Clear the valid flag so that the registry is re-validated.
        self.valid.store(false, Ordering::Relaxed);

        self.exts.remove(name)
    }

    /// Constructs a new `ExtensionRegistry` from a list of [`Extension`]s while
    /// giving you a [`WeakExtensionRegistry`] to the allocation. This allows
    /// you to add [`Weak`] self-references to the [`Extension`]s while
    /// constructing them, before wrapping them in [`Arc`]s.
    ///
    /// This is similar to [`Arc::new_cyclic`], but for `ExtensionRegistries`.
    ///
    /// Calling [`Weak::upgrade`] on a weak reference in the
    /// [`WeakExtensionRegistry`] inside your closure will return an extension
    /// with no internal (op / type / value) definitions.
    //
    // It may be possible to implement this safely using `Arc::new_cyclic`
    // directly, but the callback type does not allow for returning extra
    // data so it seems unlikely.
    pub fn new_cyclic<F, E>(
        extensions: impl IntoIterator<Item = Extension>,
        init: F,
    ) -> Result<Self, E>
    where
        F: FnOnce(Vec<Extension>, &WeakExtensionRegistry) -> Result<Vec<Extension>, E>,
    {
        let extensions = extensions.into_iter().collect_vec();

        // Unsafe internally-mutable wrapper around an extension. Important:
        // `repr(transparent)` ensures the layout is identical to `Extension`,
        // so it can be safely transmuted.
        #[repr(transparent)]
        struct ExtensionCell {
            ext: UnsafeCell<Extension>,
        }

        // Create the arcs with internal mutability, and collect weak references
        // over immutable references.
        //
        // This is safe as long as the cell mutation happens when we can guarantee
        // that the weak references are not used.
        let (arcs, weaks): (Vec<Arc<ExtensionCell>>, Vec<Weak<Extension>>) = extensions
            .iter()
            .map(|ext| {
                // Create a new arc with an empty extension sharing the name and version of the original,
                // but with no internal definitions.
                //
                // `UnsafeCell` is not sync, but we are not writing to it while the weak references are
                // being used.
                #[allow(clippy::arc_with_non_send_sync)]
                let arc = Arc::new(ExtensionCell {
                    ext: UnsafeCell::new(Extension::new(ext.name().clone(), ext.version().clone())),
                });

                // SAFETY: `ExtensionCell` is `repr(transparent)`, so it has the same layout as `Extension`.
                let weak_arc: Weak<Extension> = unsafe { mem::transmute(Arc::downgrade(&arc)) };
                (arc, weak_arc)
            })
            .unzip();

        let mut weak_registry = WeakExtensionRegistry::default();
        for (ext, weak) in extensions.iter().zip(weaks) {
            weak_registry.register(ext.name().clone(), ext.version().clone(), weak);
        }

        // Actual initialization here
        // Upgrading the weak references at any point here will access the empty extensions in the arcs.
        let extensions = init(extensions, &weak_registry)?;

        // We're done.
        let arcs: Vec<Arc<Extension>> = arcs
            .into_iter()
            .zip(extensions)
            .map(|(arc, ext)| {
                // Replace the dummy extensions with the updated ones.
                // SAFETY: The cell is only mutated when the weak references are not used.
                unsafe { *arc.ext.get() = ext };
                // Pretend the UnsafeCells never existed.
                // SAFETY: `ExtensionCell` is `repr(transparent)`, so it has the same layout as `Extension`.
                unsafe { mem::transmute::<Arc<ExtensionCell>, Arc<Extension>>(arc) }
            })
            .collect();
        Ok(ExtensionRegistry::new(arcs))
    }

    /// Copies the registry and all extensions in it, transforming each extension (after copying)
    ///  with a supplied function.
    ///
    /// This is a deeper copy than [ExtensionRegistry::clone] which
    /// shares the extensions via [Arc].
    ///
    /// The copying updates each weak-ref to refer to the newly-copied instance.
    /// The supplied `transf` function will receive each [Extension] before the weak-refs
    /// within it are reified to point to the Extension being created.
    pub fn deepcopy_transformed(
        &self,
        transf: impl Fn(&mut Extension, &Weak<Extension>),
    ) -> Result<ExtensionRegistry, ExtensionCollectionError> {
        let mut copied = HashMap::new();
        for e in self.iter_all().collect::<Vec<_>>() {
            do_copy(e, &mut copied, &transf);
        }
        Ok(ExtensionRegistry::new(copied.into_values()))
    }
}

impl IntoIterator for ExtensionRegistry {
    type Item = ExtensionVersions;

    type IntoIter = std::collections::btree_map::IntoValues<ExtensionId, ExtensionVersions>;

    fn into_iter(self) -> Self::IntoIter {
        self.exts.into_values()
    }
}

impl<'a> IntoIterator for &'a ExtensionRegistry {
    type Item = &'a ExtensionVersions;

    type IntoIter = std::collections::btree_map::Values<'a, ExtensionId, ExtensionVersions>;

    fn into_iter(self) -> Self::IntoIter {
        self.exts.values()
    }
}

impl<'a> Extend<&'a Arc<Extension>> for ExtensionRegistry {
    fn extend<T: IntoIterator<Item = &'a Arc<Extension>>>(&mut self, iter: T) {
        for ext in iter {
            self.register_if_new(ext.clone());
        }
    }
}

impl Extend<Arc<Extension>> for ExtensionRegistry {
    fn extend<T: IntoIterator<Item = Arc<Extension>>>(&mut self, iter: T) {
        for ext in iter {
            self.register_if_new(ext);
        }
    }
}

impl<'a> Extend<&'a ExtensionVersions> for ExtensionRegistry {
    fn extend<T: IntoIterator<Item = &'a ExtensionVersions>>(&mut self, iter: T) {
        for versions in iter {
            self.extend(versions.iter());
        }
    }
}

impl Extend<ExtensionVersions> for ExtensionRegistry {
    fn extend<T: IntoIterator<Item = ExtensionVersions>>(&mut self, iter: T) {
        for versions in iter {
            self.extend(versions.versions.into_values());
        }
    }
}

/// Encode/decode `ExtensionRegistry` as a list of extensions.
///
/// Any `Weak<Extension>` references inside the registry will be left unresolved.
/// Prefer using [`ExtensionRegistry::load_json`] when deserializing.
impl<'de> Deserialize<'de> for ExtensionRegistry {
    fn deserialize<D>(deserializer: D) -> Result<ExtensionRegistry, D::Error>
    where
        D: Deserializer<'de>,
    {
        let extensions: Vec<Arc<Extension>> = Vec::deserialize(deserializer)?;
        Ok(ExtensionRegistry::new(extensions))
    }
}

impl Serialize for ExtensionRegistry {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        let extensions: Vec<Arc<Extension>> = self.iter_all().cloned().collect();
        extensions.serialize(serializer)
    }
}

/// An Extension Registry containing no extensions.
pub static EMPTY_REG: ExtensionRegistry = ExtensionRegistry {
    exts: BTreeMap::new(),
    valid: AtomicBool::new(true),
};

/// An error that can occur in computing the signature of a node.
/// TODO: decide on failure modes
#[derive(Debug, Clone, Error, PartialEq, Eq)]
#[allow(missing_docs)]
#[non_exhaustive]
pub enum SignatureError {
    /// Name mismatch
    #[error("Definition name ({0}) and instantiation name ({1}) do not match.")]
    NameMismatch(TypeName, TypeName),
    /// Extension mismatch
    #[error("Definition extension ({0}) and instantiation extension ({1}) do not match.")]
    ExtensionMismatch(ExtensionId, ExtensionId),
    /// When the type arguments of the node did not match the params declared by the `OpDef`
    #[error("Type arguments of node did not match params declared by definition: {0}")]
    TypeArgMismatch(#[from] TermKindError),
    /// Invalid type arguments
    #[error("Invalid type arguments for operation")]
    InvalidTypeArgs,
    /// The weak [`Extension`] reference for a custom type has been dropped.
    #[error(
        "Type '{typ}' is defined in extension '{missing}', but the extension reference has been dropped."
    )]
    MissingTypeExtension { typ: TypeName, missing: ExtensionId },
    /// The Extension was found in the registry, but did not contain the Type(Def) referenced in the Signature
    #[error("Extension '{exn}' did not contain expected TypeDef '{typ}'")]
    ExtensionTypeNotFound { exn: ExtensionId, typ: TypeName },
    /// The bound recorded for a `CustomType` doesn't match what the `TypeDef` would compute
    #[error("Bound on CustomType ({actual}) did not match TypeDef ({expected})")]
    WrongBound {
        actual: TypeBound,
        expected: TypeBound,
    },
    /// A Type Variable's cache of its declared kind is incorrect
    #[error("Type Variable claims to be {cached} but actual declaration {actual}")]
    TypeVarDoesNotMatchDeclaration {
        actual: Box<TypeParam>,
        cached: Box<TypeParam>,
    },
    /// A type variable that was used has not been declared
    #[error("Type variable {idx} was not declared ({num_decls} in scope)")]
    FreeTypeVar { idx: usize, num_decls: usize },
    /// The result of the type application stored in a [Call]
    /// is not what we get by applying the type-args to the polymorphic function
    ///
    /// [Call]: crate::ops::dataflow::Call
    #[error(
        "Incorrect result of type application in Call - cached {cached} but expected {expected}"
    )]
    CallIncorrectlyAppliesType {
        cached: Box<Signature>,
        expected: Box<Signature>,
    },
    /// The result of the type application stored in a [`LoadFunction`]
    /// is not what we get by applying the type-args to the polymorphic function
    ///
    /// [`LoadFunction`]: crate::ops::dataflow::LoadFunction
    #[error(
        "Incorrect result of type application in LoadFunction - cached {cached} but expected {expected}"
    )]
    LoadFunctionIncorrectlyAppliesType {
        cached: Box<Signature>,
        expected: Box<Signature>,
    },

    /// Extension declaration specifies a binary compute signature function, but none
    /// was loaded.
    #[error("Binary compute signature function not loaded.")]
    MissingComputeFunc,
}

/// Concrete instantiations of types and operations defined in extensions.
trait CustomConcrete {
    /// The identifier type for the concrete object.
    type Identifier;
    /// A generic identifier to the element.
    ///
    /// This may either refer to a [`TypeName`] or an [`OpName`].
    fn def_name(&self) -> &Self::Identifier;
    /// The concrete type arguments for the instantiation.
    fn type_args(&self) -> &[TypeArg];
    /// Extension required by the instantiation.
    fn parent_extension(&self) -> &ExtensionId;
}

impl CustomConcrete for OpaqueOp {
    type Identifier = OpName;

    fn def_name(&self) -> &Self::Identifier {
        self.unqualified_id()
    }

    fn type_args(&self) -> &[TypeArg] {
        self.args()
    }

    fn parent_extension(&self) -> &ExtensionId {
        self.extension()
    }
}

impl CustomConcrete for CustomType {
    type Identifier = TypeName;

    fn def_name(&self) -> &TypeName {
        // Casts the `TypeName` to a generic string.
        self.name()
    }

    fn type_args(&self) -> &[TypeArg] {
        self.args()
    }

    fn parent_extension(&self) -> &ExtensionId {
        self.extension()
    }
}

/// A unique identifier for a extension.
///
/// The actual [`Extension`] is stored externally.
pub type ExtensionId = IdentList;

/// A extension is a set of capabilities required to execute a graph.
///
/// These are normally defined once and shared across multiple graphs and
/// operations wrapped in [`Arc`]s inside [`ExtensionRegistry`].
///
/// # Example
///
/// The following example demonstrates how to define a new extension with a
/// custom operation and a custom type.
///
/// When using `arc`s, the extension can only be modified at creation time. The
/// defined operations and types keep a [`Weak`] reference to their extension. We provide a
/// helper method [`Extension::new_arc`] to aid their definition.
///
/// ```
/// # use hugr_core::types::Signature;
/// # use hugr_core::extension::{Extension, ExtensionId, Version};
/// # use hugr_core::extension::{TypeDefBound};
/// Extension::new_arc(
///     ExtensionId::new_unchecked("my.extension"),
///     Version::new(0, 1, 0),
///     |ext, extension_ref| {
///         // Add a custom type definition
///         ext.add_type(
///             "MyType".into(),
///             vec![], // No type parameters
///             "Some type".into(),
///             TypeDefBound::any(),
///             extension_ref,
///         );
///         // Add a custom operation
///         ext.add_op(
///             "MyOp".into(),
///             "Some operation".into(),
///             Signature::new_endo([]),
///             extension_ref,
///         );
///     },
/// );
/// ```
#[derive(serde::Serialize, serde::Deserialize)]
// do not derive Clone: we need to clear the encoded_json in case of mutation.
// Implementing Clone may be possible, but is complex because OpDefs and TypeDefs
// hold WeakReferences back to the Extension.
pub struct Extension {
    /// Extension version, follows semver.
    pub version: Version,
    /// Unique identifier for the extension.
    pub name: ExtensionId,
    /// Types defined by this extension.
    types: BTreeMap<TypeName, TypeDef>,
    /// Operation declarations with serializable definitions.
    // Note: serde will serialize this because we configure with `features=["rc"]`.
    // That will clone anything that has multiple references, but each
    // OpDef should appear exactly once in this map (keyed by its name),
    // and the other references to the OpDef are from ExternalOp's in the Hugr
    // (which are serialized as OpaqueOp's i.e. Strings).
    operations: BTreeMap<OpName, Arc<OpDef>>,
    /// The JSON object loaded from disk or generated by the envelope writer.
    #[serde(skip)]
    encoded_json: OnceLock<Arc<[u8]>>,
}

impl Debug for Extension {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Extension")
            .field("version", &self.version)
            .field("name", &self.name)
            .field("types", &self.types)
            .field("operations", &self.operations)
            .finish()
    }
}

impl Extension {
    /// Creates a new extension with the given name.
    ///
    /// In most cases extensions are contained inside an [`Arc`] so that they
    /// can be shared across hugr instances and operation definitions.
    ///
    /// See [`Extension::new_arc`] for a more ergonomic way to create boxed
    /// extensions.
    #[must_use]
    pub fn new(name: ExtensionId, version: Version) -> Self {
        Self {
            name,
            version,
            types: Default::default(),
            operations: Default::default(),
            encoded_json: OnceLock::new(),
        }
    }

    /// Creates a new extension wrapped in an [`Arc`].
    ///
    /// The closure lets us use a weak reference to the arc while the extension
    /// is being built. This is necessary for calling [`Extension::add_op`] and
    /// [`Extension::add_type`].
    pub fn new_arc(
        name: ExtensionId,
        version: Version,
        init: impl FnOnce(&mut Extension, &Weak<Extension>),
    ) -> Arc<Self> {
        Arc::new_cyclic(|extension_ref| {
            let mut ext = Self::new(name, version);
            init(&mut ext, extension_ref);
            ext
        })
    }

    /// Creates a new extension wrapped in an [`Arc`], using a fallible
    /// initialization function.
    ///
    /// The closure lets us use a weak reference to the arc while the extension
    /// is being built. This is necessary for calling [`Extension::add_op`] and
    /// [`Extension::add_type`].
    pub fn try_new_arc<E>(
        name: ExtensionId,
        version: Version,
        init: impl FnOnce(&mut Extension, &Weak<Extension>) -> Result<(), E>,
    ) -> Result<Arc<Self>, E> {
        // Annoying hack around not having `Arc::try_new_cyclic` that can return
        // a Result.
        // https://github.com/rust-lang/rust/issues/75861#issuecomment-980455381
        //
        // When there is an error, we store it in `error` and return it at the
        // end instead of the partially-initialized extension.
        let mut error = None;
        let ext = Arc::new_cyclic(|extension_ref| {
            let mut ext = Self::new(name, version);
            match init(&mut ext, extension_ref) {
                Ok(()) => ext,
                Err(e) => {
                    error = Some(e);
                    ext
                }
            }
        });
        match error {
            Some(e) => Err(e),
            None => Ok(ext),
        }
    }

    /// Allows read-only access to the operations in this Extension
    #[must_use]
    pub fn get_op(&self, name: &OpNameRef) -> Option<&Arc<OpDef>> {
        self.operations.get(name)
    }

    /// Allows read-only access to the types in this Extension
    #[must_use]
    pub fn get_type(&self, type_name: &TypeNameRef) -> Option<&type_def::TypeDef> {
        self.types.get(type_name)
    }

    /// Returns the name of the extension.
    #[must_use]
    pub fn name(&self) -> &ExtensionId {
        &self.name
    }

    /// Returns the version of the extension.
    #[must_use]
    pub fn version(&self) -> &Version {
        &self.version
    }

    /// Iterator over the operations of this [`Extension`].
    pub fn operations(&self) -> impl Iterator<Item = (&OpName, &Arc<OpDef>)> {
        self.operations.iter()
    }

    /// Iterator over the types of this [`Extension`].
    pub fn types(&self) -> impl Iterator<Item = (&TypeName, &TypeDef)> {
        self.types.iter()
    }

    /// Instantiate an [`ExtensionOp`] which references an [`OpDef`] in this extension.
    ///
    /// # Panics
    ///
    /// Panics if this extension has no operation with the given `name`.
    ///
    /// # Errors
    ///
    /// Returns an error if the type arguments are invalid or signature
    /// computation fails.
    pub fn instantiate_extension_op(
        &self,
        name: &OpNameRef,
        args: impl Into<Vec<TypeArg>>,
    ) -> Result<ExtensionOp, SignatureError> {
        let op_def = self.get_op(name).expect("Op not found.");
        ExtensionOp::new(op_def.clone(), args)
    }

    /// Validates the operation definitions in the register.
    fn validate(&self) -> Result<(), SignatureError> {
        // We should validate TypeParams of TypeDefs too - https://github.com/CQCL/hugr/issues/624
        for op_def in self.operations.values() {
            op_def.validate()?;
        }
        Ok(())
    }

    /// Write this extension as JSON.
    ///
    /// Reuses its cached encoding when available.
    fn write_json(&self, mut writer: impl io::Write) -> serde_json::Result<()> {
        if let Some(encoded) = self.encoded_json.get() {
            return writer.write_all(encoded).map_err(serde_json::Error::io);
        }

        let encoded: Arc<[u8]> = serde_json::to_vec(self)?.into();
        let _ = self.encoded_json.set(encoded);
        let encoded = self
            .encoded_json
            .get()
            .expect("the extension JSON cache was just initialized");
        writer.write_all(encoded).map_err(serde_json::Error::io)
    }

    /// Deserialize an extension from a raw json value.
    ///
    /// Retains the encoded JSON in the extension's cache, to speed up future
    /// serialization. The in-memory extension may be updated during resolution
    /// to point to updated versions of transitive extension dependencies, but
    /// the original serialization always remains valid.
    ///
    /// If the encoded JSON contains additional fields not recognized by the
    /// current version of the extension, they will be ignored. These will
    /// remain in the encoded JSON cache.
    pub(crate) fn from_raw_json(encoded: &serde_json::value::RawValue) -> serde_json::Result<Self> {
        let extension: Self = serde_json::from_str(encoded.get())?;
        let _ = extension
            .encoded_json
            .set(encoded.get().as_bytes().to_vec().into());
        Ok(extension)
    }

    /// Discard an encoding before changing this extension's definition.
    fn clear_json_cache(&mut self) {
        let _ = self.encoded_json.take();
    }
}

impl PartialEq for Extension {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name && self.version == other.version
    }
}

/// An error that can occur in defining an extension registry.
#[derive(Debug, Clone, Error, PartialEq, Eq)]
#[non_exhaustive]
pub enum ExtensionRegistryError {
    /// Extension already defined.
    #[error(
        "The registry already contains an extension with id {0} and version {1}. New extension has version {2}."
    )]
    AlreadyRegistered(ExtensionId, Box<Version>, Box<Version>),
    /// A registered extension has invalid signatures.
    #[error("The extension {0} contains an invalid signature, {1}.")]
    InvalidSignature(ExtensionId, #[source] SignatureError),
}

/// An error that can occur while loading an extension registry.
#[derive(Debug, Error)]
#[non_exhaustive]
#[error("Extension registry load error")]
pub enum ExtensionRegistryLoadError {
    /// Deserialization error.
    #[error(transparent)]
    SerdeError(#[from] serde_json::Error),
    /// Error when resolving internal extension references.
    #[error(transparent)]
    ExtensionResolutionError(Box<ExtensionResolutionError>),
}

impl From<ExtensionResolutionError> for ExtensionRegistryLoadError {
    fn from(error: ExtensionResolutionError) -> Self {
        Self::ExtensionResolutionError(Box::new(error))
    }
}

/// An error that can occur in building a new extension.
#[derive(Debug, Clone, Error, PartialEq, Eq)]
#[non_exhaustive]
pub enum ExtensionBuildError {
    /// Existing [`OpDef`]
    #[error("Extension already has an op called {0}.")]
    OpDefExists(OpName),
    /// Existing [`TypeDef`]
    #[error("Extension already has an type called {0}.")]
    TypeDefExists(TypeName),
}

/// A set of extensions identified by their unique [`ExtensionId`].
#[derive(
    Clone, Debug, Display, Default, Hash, PartialEq, Eq, serde::Serialize, serde::Deserialize,
)]
#[display("[{}]", _0.iter().join(", "))]
pub struct ExtensionSet(BTreeSet<ExtensionId>);

impl ExtensionSet {
    /// Creates a new empty extension set.
    #[must_use]
    pub const fn new() -> Self {
        Self(BTreeSet::new())
    }

    /// Adds a extension to the set.
    pub fn insert(&mut self, extension: ExtensionId) {
        self.0.insert(extension.clone());
    }

    /// Returns `true` if the set contains the given extension.
    #[must_use]
    pub fn contains(&self, extension: &ExtensionId) -> bool {
        self.0.contains(extension)
    }

    /// Returns `true` if the set is a subset of `other`.
    #[must_use]
    pub fn is_subset(&self, other: &Self) -> bool {
        self.0.is_subset(&other.0)
    }

    /// Returns `true` if the set is a superset of `other`.
    #[must_use]
    pub fn is_superset(&self, other: &Self) -> bool {
        self.0.is_superset(&other.0)
    }

    /// Create a extension set with a single element.
    #[must_use]
    pub fn singleton(extension: ExtensionId) -> Self {
        let mut set = Self::new();
        set.insert(extension);
        set
    }

    /// Returns the union of two extension sets.
    #[must_use]
    pub fn union(mut self, other: Self) -> Self {
        self.0.extend(other.0);
        self
    }

    /// Returns the union of an arbitrary collection of [`ExtensionSet`]s
    pub fn union_over(sets: impl IntoIterator<Item = Self>) -> Self {
        // `union` clones the receiver, which we do not need to do here
        let mut res = ExtensionSet::new();
        for s in sets {
            res.0.extend(s.0);
        }
        res
    }

    /// The things in other which are in not in self
    #[must_use]
    pub fn missing_from(&self, other: &Self) -> Self {
        ExtensionSet::from_iter(other.0.difference(&self.0).cloned())
    }

    /// Iterate over the contained `ExtensionIds`
    pub fn iter(&self) -> impl Iterator<Item = &ExtensionId> {
        self.0.iter()
    }

    /// True if this set contains no [`ExtensionId`]s
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl From<ExtensionId> for ExtensionSet {
    fn from(id: ExtensionId) -> Self {
        Self::singleton(id)
    }
}

impl IntoIterator for ExtensionSet {
    type Item = ExtensionId;
    type IntoIter = std::collections::btree_set::IntoIter<ExtensionId>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a> IntoIterator for &'a ExtensionSet {
    type Item = &'a ExtensionId;
    type IntoIter = std::collections::btree_set::Iter<'a, ExtensionId>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl FromIterator<ExtensionId> for ExtensionSet {
    fn from_iter<I: IntoIterator<Item = ExtensionId>>(iter: I) -> Self {
        Self(BTreeSet::from_iter(iter))
    }
}

fn do_copy(
    ext: &Extension,
    copied: &mut HashMap<(ExtensionId, Version), Arc<Extension>>,
    transf: &impl Fn(&mut Extension, &Weak<Extension>),
) -> Arc<Extension> {
    let key = (ext.name.clone(), ext.version.clone());
    if let Some(arc) = copied.get(&key) {
        return arc.clone();
    };
    eprintln!("Copying {}", ext.name());
    // Copy other Extensions on which `ext` depends. This will work only for
    // acyclic dependencies (?? ALAN are cyclic dependencies between Extensions allowed ??).
    let e = Extension::new_arc(ext.name.clone(), ext.version.clone(), |e, w| {
        // If we wanted to handle cycles, we'd have to store `w` into `copied` (somehow) here.
        for (_, ty) in ext.types() {
            e.add_type(
                ty.name().clone(),
                ty.params()
                    .iter()
                    .map(|t| {
                        let mut t = t.clone();
                        update_term_exts(&mut t, copied, transf, (ext.name(), ext.version()), w);
                        t
                    })
                    .collect(),
                ty.description.clone(),
                ty.bound.clone(),
                w,
            )
            .unwrap();
        }
        for (_, op) in ext.operations() {
            let mut sf = op.signature_func().clone();
            let pft = match &mut sf {
                SignatureFunc::PolyFuncType(p) | SignatureFunc::MissingValidateFunc(p) => Some(p),
                SignatureFunc::CustomValidator(v) => Some(v.poly_func_mut()),
                SignatureFunc::CustomFunc(_) | SignatureFunc::MissingComputeFunc => None,
            };
            if let Some(pft) = pft {
                for param in pft.params_mut() {
                    update_term_exts(param, copied, transf, (ext.name(), ext.version()), w);
                }
                update_term_exts(
                    pft.body_mut().input.term_mut(),
                    copied,
                    transf,
                    (ext.name(), ext.version()),
                    w,
                );
                update_term_exts(
                    pft.body_mut().output.term_mut(),
                    copied,
                    transf,
                    (ext.name(), ext.version()),
                    w,
                );
            }

            e.add_op(op.name().clone(), op.description().to_string(), sf, w)
                .unwrap();
        }
        transf(e, w);
    });
    let prev = copied.insert(key, e.clone());
    debug_assert!(prev.is_none());
    e
}

fn update_term_exts(
    t: &mut Term,
    // Extensions (dependents) which we have already copied (i.e. finished copying)
    copied: &mut HashMap<(ExtensionId, Version), Arc<Extension>>,
    transf: &impl Fn(&mut Extension, &Weak<Extension>),
    // A single extension which we are currently in process of copying...
    ext_name: (&ExtensionId, &Version),
    // ...and the weak ref to the new Extension currently being made
    ext_weak: &Weak<Extension>,
) {
    match t {
        Term::ExtensionType(custom) => {
            for arg in custom.args_mut() {
                update_term_exts(arg, copied, transf, ext_name, ext_weak)
            }
            // We could rely on the optional serialized version and use latest if not specified,
            // but that would require a more complicated `copied` (perhaps an ExtensionRegistry?).
            // Instead assume that prior to updating the old CustomType was valid.
            let old_ext = custom.extension_ref().upgrade().unwrap();
            let new_weak = if ext_name == (&old_ext.name, &old_ext.version) {
                ext_weak.clone()
            } else {
                Arc::downgrade(&do_copy(&old_ext, copied, transf))
            };
            custom.update_extension(new_weak);
        }
        Term::FunctionType(f) => {
            update_term_exts(f.input.term_mut(), copied, transf, ext_name, ext_weak);
            update_term_exts(f.output.term_mut(), copied, transf, ext_name, ext_weak);
        }
        Term::SumType(SumType::General(general)) => {
            for row in general.rows_mut() {
                update_term_exts(row.term_mut(), copied, transf, ext_name, ext_weak);
            }
        }
        Term::ConstKind(ty) => {
            update_term_exts(ty.term_mut(), copied, transf, ext_name, ext_weak);
        }
        Term::List(elems) | Term::Tuple(elems) => {
            for elem in elems.iter_mut() {
                update_term_exts(elem, copied, transf, ext_name, ext_weak);
            }
        }
        Term::ListKind(item_type) => {
            update_term_exts(item_type, copied, transf, ext_name, ext_weak)
        }
        Term::TupleKind(item_types) => {
            update_term_exts(item_types, copied, transf, ext_name, ext_weak)
        }
        Term::ListConcat(sub_seqs) | Term::TupleConcat(sub_seqs) => {
            for seq in sub_seqs {
                update_term_exts(seq, copied, transf, ext_name, ext_weak);
            }
        }
        Term::Variable(_)
        | Term::TypeKind(_)
        | Term::StaticKind
        | Term::BoundedNatKind(_)
        | Term::StringKind
        | Term::BytesKind
        | Term::FloatKind
        | Term::BoundedNat(_)
        | Term::String(_)
        | Term::Bytes(_)
        | Term::Float(_)
        | Term::SumType(SumType::Unit { .. }) => {}
    }
}

/// Extension tests.
#[cfg(test)]
pub mod test {
    use crate::extension::{prelude::PRELUDE_ID, simple_op::MakeExtensionOp};
    use crate::std_extensions::STD_REG;
    use crate::std_extensions::arithmetic::conversions::{self, ConvertOpDef};

    // We re-export this here because mod op_def is private.
    pub use super::op_def::test::SimpleOpDef;

    use super::*;

    impl Extension {
        /// Create a new extension for testing, with a 0 version.
        pub(crate) fn new_test_arc(
            name: ExtensionId,
            init: impl FnOnce(&mut Extension, &Weak<Extension>),
        ) -> Arc<Self> {
            Self::new_arc(name, Version::new(0, 0, 0), init)
        }
        /// Create a new extension for testing, with a 0 version.
        pub(crate) fn try_new_test_arc(
            name: ExtensionId,
            init: impl FnOnce(
                &mut Extension,
                &Weak<Extension>,
            ) -> Result<(), Box<dyn std::error::Error>>,
        ) -> Result<Arc<Self>, Box<dyn std::error::Error>> {
            Self::try_new_arc(name, Version::new(0, 0, 0), init)
        }
    }

    #[test]
    fn test_register_update() {
        // Two registers that should remain the same.
        let mut reg = ExtensionRegistry::default();
        let mut reg_ref = ExtensionRegistry::default();

        let ext_1_id = ExtensionId::new("ext1").unwrap();
        let ext_2_id = ExtensionId::new("ext2").unwrap();
        let ext1 = Arc::new(Extension::new(ext_1_id.clone(), Version::new(1, 0, 0)));
        let ext1_1 = Arc::new(Extension::new(ext_1_id.clone(), Version::new(1, 1, 0)));
        let ext1_2 = Arc::new(Extension::new(ext_1_id.clone(), Version::new(0, 2, 0)));
        let ext1_1_1 = Arc::new(Extension::new(ext_1_id.clone(), Version::new(1, 1, 1)));
        let ext2 = Arc::new(Extension::new(ext_2_id, Version::new(1, 0, 0)));

        assert_eq!(
            reg.register(ext1.clone()),
            ExtensionRegisterResult::Inserted
        );
        assert_eq!(
            reg_ref.register(ext1.clone()),
            ExtensionRegisterResult::Inserted
        );
        assert_eq!(&reg, &reg_ref);

        // Compatible registration replaces the older compatible group.
        assert_eq!(
            reg.register(ext1_1.clone()),
            ExtensionRegisterResult::Replaced {
                version: Version::new(1, 0, 0)
            }
        );
        assert_eq!(reg.get("ext1").unwrap().version(), &Version::new(1, 1, 0));
        assert_eq!(reg.len_all_versions(), 1);

        reg_ref.register(ext1_1.clone());
        assert_eq!(reg.get("ext1").unwrap().version(), &Version::new(1, 1, 0));
        assert_eq!(&reg, &reg_ref);

        // Compatible lower versions do not replace a newer compatible entry.
        assert_eq!(
            reg.register(ext1.clone()),
            ExtensionRegisterResult::KeptExisting {
                version: Version::new(1, 1, 0)
            }
        );
        assert_eq!(reg.get("ext1").unwrap().version(), &Version::new(1, 1, 0));

        // Incompatible versions are retained.
        reg.register(ext1_2.clone());
        reg_ref.register(ext1_2.clone());
        assert_eq!(reg.get("ext1").unwrap().version(), &Version::new(1, 1, 0));
        assert_eq!(
            reg.get_exact("ext1", &Version::new(0, 2, 0))
                .unwrap()
                .version(),
            &Version::new(0, 2, 0)
        );
        assert_eq!(reg.len(), 1);
        assert_eq!(reg.len_all_versions(), 2);
        assert_eq!(&reg, &reg_ref);

        // Newer compatible patch versions replace older compatible entries.
        assert_eq!(
            reg.register(ext1_1_1.clone()),
            ExtensionRegisterResult::Replaced {
                version: Version::new(1, 1, 0)
            }
        );
        assert_eq!(
            reg.get_compatible("ext1", &Version::new(1, 1, 0))
                .unwrap()
                .version(),
            &Version::new(1, 1, 1)
        );
        assert_eq!(
            reg.get_compatible("ext1", &Version::new(0, 2, 0))
                .unwrap()
                .version(),
            &Version::new(0, 2, 0)
        );

        reg.register(ext2.clone());
        assert_eq!(reg.get("ext2").unwrap().version(), &Version::new(1, 0, 0));
        assert_eq!(reg.len(), 2);

        assert!(
            reg.remove_extension(&ext_1_id).unwrap().latest().version() == &Version::new(1, 1, 1)
        );
        assert_eq!(reg.len(), 1);
    }

    #[rstest::rstest]
    fn loaded_json_is_reused() {
        let json = br#"[{ "version" : "1.0.0", "name":"cached","types":{},"operations":{}}]"#;
        let registry = ExtensionRegistry::load_json(json.as_slice(), &EMPTY_REG).unwrap();
        let mut encoded = Vec::new();

        registry.write_json(&mut encoded).unwrap();

        assert_eq!(encoded, json);
    }

    #[rstest::rstest]
    fn registry_mutation_preserves_extension_json() {
        let json = br#"[{ "version" : "1.0.0", "name":"cached","types":{},"operations":{}}]"#;
        let mut registry = ExtensionRegistry::load_json(json.as_slice(), &EMPTY_REG).unwrap();
        let added_id = ExtensionId::new("added").unwrap();
        registry.register(Arc::new(Extension::new(
            added_id.clone(),
            Version::new(1, 0, 0),
        )));
        let mut encoded = Vec::new();

        registry.write_json(&mut encoded).unwrap();

        assert_ne!(encoded, json);
        let cached_extension = &json[1..json.len() - 1];
        assert!(
            encoded
                .windows(cached_extension.len())
                .any(|window| window == cached_extension)
        );
        assert_eq!(
            serde_json::from_slice::<Vec<Extension>>(&encoded)
                .unwrap()
                .len(),
            2
        );

        registry.remove_extension(&added_id);
        encoded.clear();
        registry.write_json(&mut encoded).unwrap();
        assert_eq!(encoded, json);
    }

    #[rstest::rstest]
    fn definition_mutation_invalidates_extension_json() {
        let mut extension =
            Extension::new(ExtensionId::new("cached").unwrap(), Version::new(1, 0, 0));
        extension.write_json(Vec::new()).unwrap();
        assert!(extension.encoded_json.get().is_some());

        extension
            .add_type(
                "new_type".into(),
                vec![],
                String::new(),
                TypeDefBound::any(),
                &Weak::new(),
            )
            .unwrap();

        assert!(extension.encoded_json.get().is_none());
    }

    #[test]
    fn copy_registry_updates_weakrefs() {
        // deepcopy before we start because STD_REG.to_owned shares its Extensions with other lazy/statics.
        let old_reg: ExtensionRegistry =
            STD_REG.to_owned().deepcopy_transformed(|_, _| {}).unwrap();
        let old_prelude = old_reg.get(&PRELUDE_ID).unwrap();
        let old_conversions = old_reg.get(&conversions::EXTENSION_ID).unwrap();
        let old_ty = old_prelude
            .get_type("usize")
            .unwrap()
            .instantiate([])
            .unwrap();
        let old_op = old_conversions
            .get_op(&ConvertOpDef::ifromusize.op_id())
            .unwrap()
            .clone();
        let old_op_sig = old_op.compute_signature(&[]).unwrap();
        let old_op_input = old_op_sig
            .input
            .into_iter()
            .exactly_one()
            .ok()
            .unwrap()
            .as_extension()
            .unwrap();
        assert!(Arc::ptr_eq(
            old_prelude,
            &old_ty.extension_ref().upgrade().unwrap()
        ));
        assert!(Arc::ptr_eq(
            old_conversions,
            &old_op.extension().upgrade().unwrap()
        ));
        assert!(Arc::ptr_eq(
            old_prelude,
            &old_op_input.extension_ref().upgrade().unwrap()
        ));

        let new_reg = old_reg
            .deepcopy_transformed(|e, _w| {
                if e.name() == &conversions::EXTENSION_ID {
                    e.operations.remove(&ConvertOpDef::itobool.op_id());
                }
            })
            .unwrap();
        assert!(
            old_conversions
                .get_op(&ConvertOpDef::itobool.op_id())
                .is_some()
        );

        let new_prelude = new_reg.get(&PRELUDE_ID).unwrap();
        let new_conversions = new_reg.get(&conversions::EXTENSION_ID).unwrap();
        let new_ty = new_prelude
            .get_type("usize")
            .unwrap()
            .instantiate([])
            .unwrap();
        let new_op = new_conversions
            .get_op(&ConvertOpDef::ifromusize.op_id())
            .unwrap();
        let new_op_sig = new_op.compute_signature(&[]).unwrap();
        let new_op_input = new_op_sig
            .input
            .into_iter()
            .exactly_one()
            .ok()
            .unwrap()
            .as_extension()
            .unwrap();
        // Distinct extension pointers
        assert!(!Arc::ptr_eq(
            &old_ty.extension_ref().upgrade().unwrap(),
            &new_ty.extension_ref().upgrade().unwrap()
        ));
        assert!(!Arc::ptr_eq(
            &old_op.extension().upgrade().unwrap(),
            &new_op.extension().upgrade().unwrap()
        ));
        assert!(!Arc::ptr_eq(
            &old_op_input.extension_ref().upgrade().unwrap(),
            &new_op_input.extension_ref().upgrade().unwrap()
        ));

        assert!(matches!(
            new_conversions.get_op(&ConvertOpDef::itobool.op_id()),
            None
        ));
        drop(old_reg);

        // Check old_reg really is gone
        assert_eq!(old_ty.extension_ref().upgrade(), None);
        assert_eq!(old_op.extension().upgrade(), None);
        assert_eq!(old_op_input.extension_ref().upgrade(), None);

        // But new reg still works
        assert!(Arc::ptr_eq(
            new_prelude,
            &new_ty.extension_ref().upgrade().unwrap()
        ));
        assert!(new_op.extension().upgrade().is_some());
        assert!(Arc::ptr_eq(
            new_prelude,
            &new_op_input.extension_ref().upgrade().unwrap()
        ));
    }

    mod proptest {

        use ::proptest::{collection::hash_set, prelude::*};

        use super::super::{ExtensionId, ExtensionSet};

        impl Arbitrary for ExtensionSet {
            type Parameters = ();
            type Strategy = BoxedStrategy<Self>;

            fn arbitrary_with((): Self::Parameters) -> Self::Strategy {
                hash_set(any::<ExtensionId>(), 0..3)
                    .prop_map(|extensions| extensions.into_iter().collect::<ExtensionSet>())
                    .boxed()
            }
        }
    }
}
