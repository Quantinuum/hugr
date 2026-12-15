//! Read-only access into HUGR graphs and subgraphs.

mod impls;
mod nodes_iter;
pub mod render;
mod rerooted;
mod root_checked;
pub mod sibling_subgraph;
mod syn_edge;

#[cfg(test)]
mod tests;

use ::petgraph::visit as pv;
use serde::de::Deserialize;
use std::any::type_name;
use std::borrow::Cow;
use std::collections::HashMap;

use self::render::MermaidFormatter;
pub use nodes_iter::NodesIter;
pub use rerooted::Rerooted;
pub use root_checked::{InvalidSignature, RootChecked, check_tag};
pub use sibling_subgraph::SiblingSubgraph;

use itertools::{Either, Itertools};
use portgraph::render::{DotFormat, MermaidFormat};
use portgraph::{LinkView, PortView};

use crate::core::HugrNode;
use crate::extension::ExtensionRegistry;
use crate::hugr::internal::{DefaultPGNodeMap, PortgraphNodeMap};
use crate::hugr::views::syn_edge::SynEdgeWrapper;
use crate::metadata::{Metadata, MetadataError, RawMetadataValue};
use crate::ops::{OpParent, OpTag, OpTrait, OpType, handle::NodeHandle};
use crate::types::{EdgeKind, PolyFuncType, Signature, Type};
use crate::{Direction, IncomingPort, OutgoingPort, Port};

use super::internal::{HugrInternals, HugrMutInternals};
use super::validate::ValidationContext;
use super::{Hugr, HugrMut, Node, ValidationError};

/// A trait for inspecting HUGRs.
/// For end users we intend this to be superseded by region-specific APIs.
pub trait HugrView: HugrInternals {
    /// The distinguished node from where operations are applied, commonly
    /// defining a region of interest.
    ///
    /// This node represents the execution entrypoint of the HUGR. When running
    /// local graph analysis or optimizations, the region defined under this
    /// node will be used as the starting point.
    fn entrypoint(&self) -> Self::Node;

    /// Returns the operation type of the entrypoint node.
    #[inline]
    fn entrypoint_optype(&self) -> &OpType {
        self.get_optype(self.entrypoint())
    }

    /// An operation tag that is guaranteed to represent the
    /// [`HugrView::entrypoint`] node operation.
    ///
    /// The specificity of the tag may vary depending on the HUGR view.
    /// [`OpTag::Any`] may be returned for any node, but more specific tags may
    /// be used instead.
    ///
    /// The tag returned may vary if the entrypoint node's operation is modified,
    /// or if the entrypoint node is replaced with another node.
    #[inline]
    fn entrypoint_tag(&self) -> OpTag {
        self.entrypoint_optype().tag()
    }

    /// Returns a non-mutable view of the HUGR with a different entrypoint.
    ///
    /// For a mutable view, use [`HugrMut::with_entrypoint_mut`] instead.
    ///
    /// # Panics
    ///
    /// Panics if the entrypoint node is not valid in the HUGR.
    fn with_entrypoint(&self, entrypoint: Self::Node) -> Rerooted<&Self>
    where
        Self: Sized,
    {
        Rerooted::new(self, entrypoint)
    }

    /// A pointer to the module region defined at the root of the HUGR.
    ///
    /// This node is the root node of the node hierarchy. It is the ancestor of
    /// all other nodes in the HUGR.
    ///
    /// Operations applied to a hugr normally start at the
    /// [`HugrView::entrypoint`] instead.
    fn module_root(&self) -> Self::Node;

    /// Returns `true` if the node exists in the HUGR.
    fn contains_node(&self, node: Self::Node) -> bool;

    /// Returns the parent of a node.
    fn get_parent(&self, node: Self::Node) -> Option<Self::Node>;

    /// Returns the metadata associated with a node.
    ///
    /// Looks up metadata under `M::KEY`, then under entries of `M::ALIASES` in order.
    ///
    /// For a non type-safe accessor use [`HugrView::get_metadata_any`] instead.
    #[inline]
    fn get_metadata<M: Metadata>(&self, node: Self::Node) -> Option<<M as Metadata>::Type<'_>> {
        std::iter::once(<M as Metadata>::KEY)
            .chain(<M as Metadata>::ALIASES.iter().copied())
            .find_map(|key| self.get_metadata_any(node, key))
            .and_then(|value| <<M as Metadata>::Type<'_> as Deserialize>::deserialize(value).ok())
    }

    /// Returns the metadata associated with a node, differentiating between a missing and
    /// invalid payload.
    ///
    /// If there is no metadata found with a key matching `M::KEY` or `M::ALIASES`, returns Ok(None)
    /// If metadata is present but it does not deserialize into M, return Err
    /// Otherwise, return Ok(Some(metadata)).
    #[inline]
    fn try_get_metadata<M: Metadata>(
        &self,
        node: Self::Node,
    ) -> Result<Option<<M as Metadata>::Type<'_>>, MetadataError> {
        if let Some(raw_value) = std::iter::once(<M as Metadata>::KEY)
            .chain(<M as Metadata>::ALIASES.iter().copied())
            .find_map(|key| self.get_metadata_any(node, key))
        {
            <<M as Metadata>::Type<'_> as Deserialize>::deserialize(raw_value)
                .map_err(|json_err| {
                    MetadataError::MetadataDeserializationError(type_name::<M>(), json_err)
                })
                .map(Some)
        } else {
            Ok(None)
        }
    }

    /// Returns a metadata entry associated with a node and a string key.
    ///
    /// When possible, prefer using the type-safe accessor [`HugrView::get_metadata`] instead.
    #[inline]
    fn get_metadata_any(
        &self,
        node: Self::Node,
        key: impl AsRef<str>,
    ) -> Option<&RawMetadataValue> {
        if !self.contains_node(node) {
            return None;
        }
        self.node_metadata_map(node).get(key.as_ref())
    }

    /// Returns the operation type of a node.
    ///
    /// # Panics
    ///
    /// If the node is not in the graph.
    fn get_optype(&self, node: Self::Node) -> &OpType;

    /// Returns the number of nodes in the HUGR.
    fn num_nodes(&self) -> usize;

    /// Returns the number of edges in the HUGR.
    fn num_edges(&self) -> usize;

    /// Number of ports in node for a given direction.
    fn num_ports(&self, node: Self::Node, dir: Direction) -> usize;

    /// Number of inputs to a node.
    /// Shorthand for [`num_ports`][HugrView::num_ports]`(node, Direction::Incoming)`.
    #[inline]
    fn num_inputs(&self, node: Self::Node) -> usize {
        self.num_ports(node, Direction::Incoming)
    }

    /// Number of outputs from a node.
    /// Shorthand for [`num_ports`][HugrView::num_ports]`(node, Direction::Outgoing)`.
    #[inline]
    fn num_outputs(&self, node: Self::Node) -> usize {
        self.num_ports(node, Direction::Outgoing)
    }

    /// Iterates over the all the nodes in the HUGR.
    ///
    /// This iterator returns every node in the HUGR. In most cases, you will
    /// want to use [`HugrView::entry_descendants`] instead to get the nodes
    /// that are reachable from the entrypoint.
    ///
    /// See also [`HugrView::descendants`] and [`HugrView::children`] for more
    /// general iterators.
    fn nodes(&self) -> impl Iterator<Item = Self::Node> + Clone;

    /// Iterator over ports of node in a given direction.
    fn node_ports(&self, node: Self::Node, dir: Direction) -> impl Iterator<Item = Port> + Clone;

    /// Iterator over output ports of node.
    /// Like [`node_ports`][HugrView::node_ports]`(node, Direction::Outgoing)`
    /// but preserves knowledge that the ports are [`OutgoingPort`]s.
    #[inline]
    fn node_outputs(&self, node: Self::Node) -> impl Iterator<Item = OutgoingPort> + Clone {
        self.node_ports(node, Direction::Outgoing)
            .map(|p| p.as_outgoing().unwrap())
    }

    /// Iterator over inputs ports of node.
    /// Like [`node_ports`][HugrView::node_ports]`(node, Direction::Incoming)`
    /// but preserves knowledge that the ports are [`IncomingPort`]s.
    #[inline]
    fn node_inputs(&self, node: Self::Node) -> impl Iterator<Item = IncomingPort> + Clone {
        self.node_ports(node, Direction::Incoming)
            .map(|p| p.as_incoming().unwrap())
    }

    /// Iterator over both the input and output ports of node.
    fn all_node_ports(&self, node: Self::Node) -> impl Iterator<Item = Port> + Clone;

    /// Iterator over the nodes and ports connected to a port.
    fn linked_ports(
        &self,
        node: Self::Node,
        port: impl Into<Port>,
    ) -> impl Iterator<Item = (Self::Node, Port)> + Clone;

    /// Iterator over all the nodes and ports connected to a node in a given direction.
    fn all_linked_ports(
        &self,
        node: Self::Node,
        dir: Direction,
    ) -> Either<
        impl Iterator<Item = (Self::Node, OutgoingPort)>,
        impl Iterator<Item = (Self::Node, IncomingPort)>,
    > {
        match dir {
            Direction::Incoming => Either::Left(
                self.node_inputs(node)
                    .flat_map(move |port| self.linked_outputs(node, port)),
            ),
            Direction::Outgoing => Either::Right(
                self.node_outputs(node)
                    .flat_map(move |port| self.linked_inputs(node, port)),
            ),
        }
    }

    /// Iterator over all the nodes and ports connected to a node's inputs.
    fn all_linked_outputs(
        &self,
        node: Self::Node,
    ) -> impl Iterator<Item = (Self::Node, OutgoingPort)> {
        self.all_linked_ports(node, Direction::Incoming)
            .left()
            .unwrap()
    }

    /// Iterator over all the nodes and ports connected to a node's outputs.
    fn all_linked_inputs(
        &self,
        node: Self::Node,
    ) -> impl Iterator<Item = (Self::Node, IncomingPort)> {
        self.all_linked_ports(node, Direction::Outgoing)
            .right()
            .unwrap()
    }

    /// If there is exactly one port connected to this port, return
    /// it and its node.
    fn single_linked_port(
        &self,
        node: Self::Node,
        port: impl Into<Port>,
    ) -> Option<(Self::Node, Port)> {
        self.linked_ports(node, port).exactly_one().ok()
    }

    /// If there is exactly one `OutgoingPort` connected to this `IncomingPort`, return
    /// it and its node.
    fn single_linked_output(
        &self,
        node: Self::Node,
        port: impl Into<IncomingPort>,
    ) -> Option<(Self::Node, OutgoingPort)> {
        self.single_linked_port(node, port.into())
            .map(|(n, p)| (n, p.as_outgoing().unwrap()))
    }

    /// If there is exactly one `IncomingPort` connected to this `OutgoingPort`, return
    /// it and its node.
    fn single_linked_input(
        &self,
        node: Self::Node,
        port: impl Into<OutgoingPort>,
    ) -> Option<(Self::Node, IncomingPort)> {
        self.single_linked_port(node, port.into())
            .map(|(n, p)| (n, p.as_incoming().unwrap()))
    }
    /// Iterator over the nodes and output ports connected to a given *input* port.
    /// Like [`linked_ports`][HugrView::linked_ports] but preserves knowledge
    /// that the linked ports are [`OutgoingPort`]s.
    fn linked_outputs(
        &self,
        node: Self::Node,
        port: impl Into<IncomingPort>,
    ) -> impl Iterator<Item = (Self::Node, OutgoingPort)> {
        self.linked_ports(node, port.into())
            .map(|(n, p)| (n, p.as_outgoing().unwrap()))
    }

    /// Iterator over the nodes and input ports connected to a given *output* port
    /// Like [`linked_ports`][HugrView::linked_ports] but preserves knowledge
    /// that the linked ports are [`IncomingPort`]s.
    fn linked_inputs(
        &self,
        node: Self::Node,
        port: impl Into<OutgoingPort>,
    ) -> impl Iterator<Item = (Self::Node, IncomingPort)> {
        self.linked_ports(node, port.into())
            .map(|(n, p)| (n, p.as_incoming().unwrap()))
    }

    /// Iterator the links between two nodes.
    fn node_connections(
        &self,
        node: Self::Node,
        other: Self::Node,
    ) -> impl Iterator<Item = [Port; 2]> + Clone;

    /// Returns whether a port is connected.
    fn is_linked(&self, node: Self::Node, port: impl Into<Port>) -> bool {
        self.linked_ports(node, port).next().is_some()
    }

    /// Returns an iterator over the direct children of node.
    fn children(&self, node: Self::Node) -> impl DoubleEndedIterator<Item = Self::Node> + Clone;

    /// Returns an iterator over all the descendants of a node,
    /// including the node itself.
    ///
    /// Yields the node itself first, followed by its children in breath-first order.
    fn descendants(&self, node: Self::Node) -> impl Iterator<Item = Self::Node> + Clone;

    /// Returns an iterator over all the descendants of the hugr entrypoint,
    /// including the node itself.
    ///
    /// Yields the node itself first, followed by its children in breath-first order.
    fn entry_descendants(&self) -> impl Iterator<Item = Self::Node> + Clone {
        self.descendants(self.entrypoint())
    }

    /// Returns the first child of the specified node (if it is a parent).
    /// Useful because `x.children().next()` leaves x borrowed.
    fn first_child(&self, node: Self::Node) -> Option<Self::Node> {
        self.children(node).next()
    }

    /// Iterates over neighbour nodes in the given direction.
    /// May contain duplicates if the graph has multiple links between nodes.
    fn neighbours(
        &self,
        node: Self::Node,
        dir: Direction,
    ) -> impl Iterator<Item = Self::Node> + Clone;

    /// Iterates over the input neighbours of the `node`.
    /// Shorthand for [`neighbours`][HugrView::neighbours]`(node, Direction::Incoming)`.
    #[inline]
    fn input_neighbours(&self, node: Self::Node) -> impl Iterator<Item = Self::Node> + Clone {
        self.neighbours(node, Direction::Incoming)
    }

    /// Iterates over the output neighbours of the `node`.
    /// Shorthand for [`neighbours`][HugrView::neighbours]`(node, Direction::Outgoing)`.
    #[inline]
    fn output_neighbours(&self, node: Self::Node) -> impl Iterator<Item = Self::Node> + Clone {
        self.neighbours(node, Direction::Outgoing)
    }

    /// Iterates over the input and output neighbours of the `node` in sequence.
    fn all_neighbours(&self, node: Self::Node) -> impl Iterator<Item = Self::Node> + Clone;

    /// Get the input and output child nodes of a dataflow parent.
    /// If the node isn't a dataflow parent, then return None
    #[inline]
    fn get_io(&self, node: Self::Node) -> Option<[Self::Node; 2]> {
        let op = self.get_optype(node);
        // Nodes outside the view have no children (and a non-DataflowParent OpType::default())
        if OpTag::DataflowParent.is_superset(op.tag()) {
            self.children(node).take(2).collect_vec().try_into().ok()
        } else {
            None
        }
    }

    /// Returns the function type defined by this dataflow HUGR.
    ///
    /// If the HUGR entrypoint is a [`DataflowParent`][crate::ops::DataflowParent], returns the
    /// signature declared by that operation for its child dataflow graph.
    /// Otherwise, returns `None`.
    ///
    /// In contrast to [`poly_func_type`][HugrView::poly_func_type], this
    /// method always returns a concrete [`Signature`].
    fn inner_function_type(&self) -> Option<Cow<'_, Signature>> {
        self.entrypoint_optype().inner_function_type()
    }

    /// Returns the function type defined by this HUGR, i.e. `Some` iff the entrypoint is
    /// a [`FuncDecl`][crate::ops::FuncDecl] or [`FuncDefn`][crate::ops::FuncDefn].
    fn poly_func_type(&self) -> Option<PolyFuncType> {
        match self.entrypoint_optype() {
            OpType::FuncDecl(decl) => Some(decl.signature().clone()),
            OpType::FuncDefn(defn) => Some(defn.signature().clone()),
            _ => None,
        }
    }

    /// A view of a flat region, including ordering constraints from nonlocal edges,
    /// suitable for use with petgraph algorithms.
    fn scheduling_graph(&self, parent: Self::Node) -> SchedulingGraph<'_, Self>;

    /// Return the mermaid representation of the underlying hierarchical graph.
    ///
    /// The hierarchy is represented using subgraphs. Edges are labelled with
    /// their source and target ports.
    fn mermaid_string(&self) -> String {
        self.mermaid_string_with_formatter(self.mermaid_format())
    }

    /// Return the mermaid representation of the underlying hierarchical graph
    /// according to the provided [`MermaidFormatter`] formatting options.
    ///
    /// The hierarchy is represented using subgraphs. Edges are labelled with
    /// their source and target ports.
    fn mermaid_string_with_formatter(&self, formatter: MermaidFormatter<Self>) -> String;

    /// Construct a mermaid representation of the underlying hierarchical graph.
    ///
    /// Options can be set on the returned [`MermaidFormatter`] struct, before
    /// generating the String with [`MermaidFormatter::finish`].
    ///
    /// The hierarchy is represented using subgraphs. Edges are labelled with
    /// their source and target ports.
    fn mermaid_format(&self) -> MermaidFormatter<'_, Self> {
        MermaidFormatter::new(self).with_entrypoint(self.entrypoint())
    }

    /// Return the graphviz representation of the underlying graph and hierarchy side by side.
    ///
    /// Deprecated, use the [`HugrView::mermaid_string`] format instead.
    #[deprecated(since = "0.29.4", note = "Use `mermaid_string` instead.")]
    fn dot_string(&self) -> String
    where
        Self: Sized;

    /// If a node has a static input, return the source node.
    fn static_source(&self, node: Self::Node) -> Option<Self::Node> {
        self.linked_outputs(node, self.get_optype(node).static_input_port()?)
            .next()
            .map(|(n, _)| n)
    }

    /// If a node has a static output, return the targets.
    fn static_targets(
        &self,
        node: Self::Node,
    ) -> Option<impl Iterator<Item = (Self::Node, IncomingPort)>> {
        Some(self.linked_inputs(node, self.get_optype(node).static_output_port()?))
    }

    /// Get the "signature" (incoming and outgoing types) of a node, non-Value
    /// kind ports will be missing.
    fn signature(&self, node: Self::Node) -> Option<Cow<'_, Signature>> {
        self.get_optype(node).dataflow_signature()
    }

    /// Iterator over all ports in a direction that have Value type, along with
    /// their corresponding types.
    fn value_types(&self, node: Self::Node, dir: Direction) -> impl Iterator<Item = (Port, Type)> {
        self.get_optype(node).value_types(dir)
    }

    /// Iterator over all incoming ports that have Value type, along
    /// with corresponding types.
    fn in_value_types(&self, node: Self::Node) -> impl Iterator<Item = (IncomingPort, Type)> {
        self.get_optype(node).value_input_types()
    }

    /// Iterator over all outgoing ports that have Value type, along
    /// with corresponding types.
    fn out_value_types(&self, node: Self::Node) -> impl Iterator<Item = (OutgoingPort, Type)> {
        self.get_optype(node).value_output_types()
    }

    /// Returns the set of extensions used by the HUGR.
    ///
    /// This set contains all extensions required to define the operations and
    /// types in the HUGR.
    fn extensions(&self) -> &ExtensionRegistry;

    /// Check the validity of the underlying HUGR.
    fn validate(&self) -> Result<(), ValidationError<Self::Node>>
    where
        Self: Sized,
    {
        let mut validator = ValidationContext::new(self);
        validator.validate()
    }

    /// Extracts a HUGR containing the parent node and all its descendants.
    ///
    /// Returns a new HUGR and a map from the nodes in the source HUGR to the
    /// nodes in the extracted HUGR. The new HUGR entrypoint corresponds to the
    /// extracted `parent` node.
    ///
    /// Edges that connected to nodes outside the parent node are not
    /// included in the new HUGR.
    ///
    /// If the parent is not a module, the returned HUGR will contain some
    /// additional nodes to contain the new entrypoint. E.g. if the optype must
    /// be contained in a dataflow region, a module with a function definition
    /// will be created to contain it.
    fn extract_hugr(
        &self,
        parent: Self::Node,
    ) -> (Hugr, impl ExtractionResult<Self::Node> + 'static);
}

/// Records the result of extracting a Hugr via [`HugrView::extract_hugr`].
///
/// Contains a map from the nodes in the source HUGR to the nodes in the extracted
/// HUGR, using their respective `Node` types.
pub trait ExtractionResult<SourceN> {
    /// Returns the node in the extracted HUGR that corresponds to the given
    /// node in the source HUGR.
    ///
    /// If the source node was not a descendant of the entrypoint, the result
    /// is undefined.
    fn extracted_node(&self, node: SourceN) -> Node;
}

/// A node map that defaults to the identity function if the node is not found.
struct DefaultNodeMap(HashMap<Node, Node>);

impl ExtractionResult<Node> for DefaultNodeMap {
    #[inline]
    fn extracted_node(&self, node: Node) -> Node {
        self.0.get(&node).copied().unwrap_or(node)
    }
}

impl<S: HugrNode> ExtractionResult<S> for HashMap<S, Node> {
    #[inline]
    fn extracted_node(&self, node: S) -> Node {
        self[&node]
    }
}

/// A graph of a flat region of a Hugr, including ordering constraints from nonlocal edges
pub struct SchedulingGraph<'a, V: HugrView + ?Sized + 'a> {
    graph: SynEdgeWrapper<portgraph::view::FlatRegion<'a, V::RegionPortgraph<'a>>>,
    node_map: V::RegionPortgraphNodes,
    region_parent: V::Node,
    /// Local slot zero belongs to the hierarchy anchor.
    local_ops: Option<&'a [OpType]>,
}

impl<'a, V: HugrView + 'a> SchedulingGraph<'a, V> {
    /// Get the parent node of the region represented by this scheduling graph
    pub fn region_parent(&self) -> V::Node {
        self.region_parent
    }

    /// Converts a `V::Node` index in the original Hugr into
    /// an index in [Self::petgraph]
    ///
    /// # Panics
    ///
    /// If `n` is not a child of [Self::region_parent]
    pub fn node_to_pg(&self, n: V::Node) -> portgraph::NodeIndex {
        self.node_map.to_portgraph(n)
    }

    /// Converts the index of a node in [Self::petgraph] to the corresponding
    /// `V::Node` of the original Hugr.
    ///
    /// # Panics
    ///
    /// If `n` is not a node in `Self::petgraph`
    pub fn pg_to_node(&self, n: portgraph::NodeIndex) -> V::Node {
        self.node_map.from_portgraph(n)
    }

    /// Borrow the operation at a local index without looking up its global handle.
    ///
    /// Use indices from this schedule's [Self::petgraph] only. Returns `None`
    /// if the backend has no local operation table. In that case, use
    /// [Self::pg_to_node] and [HugrView::get_optype].
    pub fn local_optype(&self, node: portgraph::NodeIndex) -> Option<&'a OpType> {
        self.local_ops.map(|ops| &ops[node.index() - 1])
    }

    /// Extracts the map between `V::Node` and the [NodeIndex] used in [Self::petgraph],
    /// discarding the rest of `self`.
    ///
    /// [NodeIndex]: portgraph::NodeIndex
    pub fn into_node_map(self) -> V::RegionPortgraphNodes {
        self.node_map
    }

    // Just ignore the syn edges. Use at own peril!
    fn portgraph_no_syn_edges(
        self,
    ) -> (
        portgraph::view::FlatRegion<'a, V::RegionPortgraph<'a>>,
        V::RegionPortgraphNodes,
    ) {
        (self.graph.region_view, self.node_map)
    }

    /// Access to the graph, sufficient to allow [pv::Topo]
    pub fn petgraph(
        &self,
    ) -> impl pv::NodeCount
    + pv::IntoNodeIdentifiers
    + pv::IntoEdgeReferences
    + pv::IntoNeighborsDirected
    + pv::Visitable<NodeId = portgraph::NodeIndex> {
        &self.graph
    }
}

impl HugrView for Hugr {
    #[inline]
    fn entrypoint(&self) -> Self::Node {
        self.entrypoint.into()
    }

    #[inline]
    fn module_root(&self) -> Self::Node {
        let node: Self::Node = self.module_root.into();
        let handle = node.try_cast();
        debug_assert!(
            handle.is_some(),
            "The root node in a HUGR must be a module."
        );
        handle.unwrap()
    }

    #[inline]
    fn contains_node(&self, node: Self::Node) -> bool {
        self.graph.contains_node(node.into_portgraph())
    }

    #[inline]
    fn get_parent(&self, node: Self::Node) -> Option<Self::Node> {
        if !check_valid_non_root(self, node) {
            return None;
        }
        self.hierarchy.parent(node.into_portgraph()).map(Into::into)
    }

    #[inline]
    fn get_optype(&self, node: Node) -> &OpType {
        panic_invalid_node(self, node);
        self.op_types.get(node.into_portgraph())
    }

    #[inline]
    fn num_nodes(&self) -> usize {
        self.graph.node_count()
    }

    #[inline]
    fn num_edges(&self) -> usize {
        self.graph.link_count()
    }

    #[inline]
    fn num_ports(&self, node: Self::Node, dir: Direction) -> usize {
        self.graph.num_ports(node.into_portgraph(), dir)
    }

    #[inline]
    fn nodes(&self) -> impl Iterator<Item = Node> + Clone {
        self.graph.nodes_iter().map_into()
    }

    #[inline]
    fn node_ports(&self, node: Node, dir: Direction) -> impl Iterator<Item = Port> + Clone {
        self.graph
            .port_offsets(node.into_portgraph(), dir)
            .map_into()
    }

    #[inline]
    fn all_node_ports(&self, node: Node) -> impl Iterator<Item = Port> + Clone {
        self.graph
            .all_port_offsets(node.into_portgraph())
            .map_into()
    }

    #[inline]
    fn linked_ports(
        &self,
        node: Node,
        port: impl Into<Port>,
    ) -> impl Iterator<Item = (Node, Port)> + Clone {
        let port = port.into();

        let port = self
            .graph
            .port_index(node.into_portgraph(), port.pg_offset())
            .unwrap();
        self.graph.port_links(port).map(|(_, link)| {
            let port = link.port();
            let node = self.graph.port_node(port).unwrap();
            let offset = self.graph.port_offset(port).unwrap();
            (node.into(), offset.into())
        })
    }

    #[inline]
    fn node_connections(&self, node: Node, other: Node) -> impl Iterator<Item = [Port; 2]> + Clone {
        self.graph
            .get_connections(node.into_portgraph(), other.into_portgraph())
            .map(|(p1, p2)| {
                [p1, p2].map(|link| self.graph.port_offset(link.port()).unwrap().into())
            })
    }

    #[inline]
    fn children(&self, node: Self::Node) -> impl DoubleEndedIterator<Item = Self::Node> + Clone {
        self.hierarchy.children(node.into_portgraph()).map_into()
    }

    #[inline]
    fn descendants(&self, node: Self::Node) -> impl Iterator<Item = Self::Node> + Clone {
        self.hierarchy.descendants(node.into_portgraph()).map_into()
    }

    #[inline]
    fn neighbours(&self, node: Node, dir: Direction) -> impl Iterator<Item = Node> + Clone {
        self.graph.neighbours(node.into_portgraph(), dir).map_into()
    }

    #[inline]
    fn all_neighbours(&self, node: Node) -> impl Iterator<Item = Node> + Clone {
        self.graph.all_neighbours(node.into_portgraph()).map_into()
    }

    fn mermaid_string_with_formatter(&self, formatter: MermaidFormatter<Self>) -> String {
        self.graph
            .mermaid_format()
            .with_hierarchy(&self.hierarchy)
            .with_node_style(render::node_style(self, formatter.clone()))
            .with_edge_style(render::edge_style(self, formatter))
            .finish()
    }

    fn dot_string(&self) -> String
    where
        Self: Sized,
    {
        let formatter = MermaidFormatter::new(self).with_entrypoint(self.entrypoint());
        self.graph
            .dot_format()
            .with_hierarchy(&self.hierarchy)
            .with_node_style(render::node_style(self, formatter.clone()))
            .with_port_style(render::port_style(self))
            .with_edge_style(render::edge_style(self, formatter))
            .finish()
    }

    #[inline]
    fn extensions(&self) -> &ExtensionRegistry {
        &self.extensions
    }

    #[inline]
    fn extract_hugr(&self, target: Node) -> (Hugr, impl ExtractionResult<Node> + 'static) {
        self.extract_with_map(target)
    }

    fn scheduling_graph(&self, parent: Self::Node) -> SchedulingGraph<'_, Self> {
        let root = parent.into_portgraph();
        let region_view =
            portgraph::view::FlatRegion::new_without_root(&self.graph, &self.hierarchy, root);
        SchedulingGraph::from_region(
            self,
            parent,
            region_view,
            DefaultPGNodeMap,
            self.children(parent),
        )
    }
}

impl Hugr {
    /// Return an owned map so views backed by a temporary Hugr can reuse extraction.
    pub(super) fn extract_with_map(
        &self,
        target: Node,
    ) -> (Hugr, impl ExtractionResult<Node> + 'static + use<>) {
        // Shortcircuit if the extracted HUGR is the same as the original
        if target == self.module_root().node() {
            return (self.clone(), DefaultNodeMap(HashMap::new()));
        }

        // Initialize a new HUGR with the desired entrypoint operation.
        // If we cannot create a new hugr with the parent's optype (e.g. if it's a `BasicBlock`),
        // find the first ancestor that can be extracted and use that instead.
        //
        // The final entrypoint will be set to the original `parent`.
        let mut parent = target;
        let mut extracted = loop {
            let parent_op = self.get_optype(parent).clone();
            if let Ok(hugr) = Hugr::new_with_entrypoint(parent_op) {
                break hugr;
            }
            // If the operation is not extractable, try the parent.
            // This loop always terminates, since at least the module root is extractable.
            parent = self
                .get_parent(parent)
                .expect("The module root is always extractable");
        };

        // The entrypoint and its parent in the newly created HUGR.
        // These will be replaced with nodes from the original HUGR.
        let old_entrypoint = extracted.entrypoint();
        let old_parent = extracted.get_parent(old_entrypoint);

        let inserted = extracted.insert_from_view(old_entrypoint, &self.with_entrypoint(parent));
        let new_entrypoint = inserted.inserted_entrypoint;

        match old_parent {
            Some(old_parent) => {
                // Depending on the entrypoint operation, the old entrypoint may
                // be connected to other nodes (dataflow region input/outputs).
                let old_ins = extracted
                    .node_inputs(old_entrypoint)
                    .flat_map(|inp| {
                        extracted
                            .linked_outputs(old_entrypoint, inp)
                            .map(move |link| (inp, link))
                    })
                    .collect_vec();
                let old_outs = extracted
                    .node_outputs(old_entrypoint)
                    .flat_map(|out| {
                        extracted
                            .linked_inputs(old_entrypoint, out)
                            .map(move |link| (out, link))
                    })
                    .collect_vec();
                // Replace the node
                extracted.set_entrypoint(inserted.node_map[&target]);
                extracted.remove_node(old_entrypoint);
                extracted.set_parent(new_entrypoint, old_parent);
                // Reconnect the inputs and outputs to the new entrypoint
                for (inp, (neigh, neigh_out)) in old_ins {
                    extracted.connect(neigh, neigh_out, new_entrypoint, inp);
                }
                for (out, (neigh, neigh_in)) in old_outs {
                    extracted.connect(new_entrypoint, out, neigh, neigh_in);
                }
            }
            // The entrypoint a module op
            None => {
                extracted.set_entrypoint(inserted.node_map[&target]);
                extracted.set_module_root(new_entrypoint);
                extracted.remove_node(old_entrypoint);
            }
        }
        (extracted, DefaultNodeMap(inserted.node_map))
    }
}

impl<'a, V: HugrView<Node = Node> + 'a> SchedulingGraph<'a, V> {
    /// Attach the payloads for local nodes starting at index one.
    pub(super) fn with_local_ops(mut self, ops: &'a [OpType]) -> Self {
        self.local_ops = Some(ops);
        self
    }

    /// Build a schedule using the indices of the supplied sibling graph.
    pub(super) fn from_region(
        hugr: &'a V,
        parent: Node,
        region_view: portgraph::view::FlatRegion<'a, V::RegionPortgraph<'a>>,
        node_map: V::RegionPortgraphNodes,
        producers: impl Iterator<Item = Node>,
    ) -> Self {
        let syn_edges = calc_syn_edges(hugr, parent, &node_map, producers);
        Self {
            graph: SynEdgeWrapper {
                region_view,
                syn_edges,
            },
            node_map,
            region_parent: parent,
            local_ops: None,
        }
    }
}

/// Add ordering constraints for values captured by a nested region.
/// Pass all children if the representation cannot identify potential producers.
fn calc_syn_edges<H: HugrView<Node = Node>>(
    hugr: &H,
    parent: H::Node,
    map: &impl PortgraphNodeMap<Node>,
    producers: impl Iterator<Item = Node>,
) -> Vec<(portgraph::NodeIndex, portgraph::NodeIndex)> {
    let mut syn_edges = Vec::new();
    if OpTag::DataflowParent.is_superset(hugr.get_optype(parent).tag()) {
        let mut cache: HashMap<H::Node, H::Node> = HashMap::new();
        fn find_sib_anc<N: HugrNode>(
            n: N,
            hugr: &(impl HugrView<Node = N> + ?Sized),
            cache: &mut HashMap<N, N>,
            parent: N,
        ) -> Option<N> {
            // If we don't hit parent, it's a Dom edge, so ignore.
            let p = hugr.get_parent(n)?;
            if p == parent {
                return Some(n);
            }
            match cache.get(&p) {
                Some(&cached) => Some(cached),
                None => {
                    // can't be borrowing cache during recursive call
                    let anc = find_sib_anc(p, hugr, cache, parent);
                    if let Some(anc) = anc {
                        cache.insert(p, anc);
                    }
                    anc
                }
            }
        }
        for child in producers {
            for (p, _) in hugr.out_value_types(child) {
                for (tgt, _) in hugr.linked_inputs(child, p) {
                    if let Some(tgt_anc) = find_sib_anc(tgt, hugr, &mut cache, parent)
                        && tgt_anc != tgt
                    {
                        syn_edges.push((map.to_portgraph(child), map.to_portgraph(tgt_anc)));
                    }
                }
            }
        }
    }
    syn_edges
}

/// Like [HugrView::scheduling_graph], but returns a [SchedulingGraph] that owns its own view of the region,
/// taken from the Hugr.
///
/// The API is designed for `hugr-persistent` and allows to implement [HugrView] such that
/// [HugrInternals::RegionPortgraph] is not tied to the original view but rather an owned
/// temporary [Hugr].
pub fn owned_scheduling_graph<'a, N: HugrNode, V>(
    hugr: Hugr,
    region_parent: N,
    node_map: V::RegionPortgraphNodes,
) -> SchedulingGraph<'a, V>
where
    V: for<'p> HugrView<
            Node = N,
            RegionPortgraph<'p> = portgraph::MultiPortGraph<u32, u32, u32>,
            RegionPortgraphNodes = HashMap<N, Node>,
        > + 'a,
{
    let parent = node_map[&region_parent];
    let root = parent.into_portgraph();
    let syn_edges = calc_syn_edges(&hugr, parent, &DefaultPGNodeMap, hugr.children(parent));
    let region_view =
        portgraph::view::FlatRegion::new_without_root(hugr.graph, hugr.hierarchy, root);

    let graph = SynEdgeWrapper {
        region_view,
        syn_edges,
    };
    SchedulingGraph {
        graph,
        node_map,
        region_parent,
        local_ops: None,
    }
}

/// Trait implementing methods on port iterators.
pub trait PortIterator<P>: Iterator<Item = (Node, P)>
where
    P: Into<Port> + Copy,
    Self: Sized,
{
    /// Filter an iterator of node-ports to only dataflow dependency specifying
    /// ports (Value and `StateOrder`)
    fn dataflow_ports_only(
        self,
        hugr: &impl HugrView<Node = Node>,
    ) -> impl Iterator<Item = (Node, P)> {
        self.filter_edge_kind(
            |kind| matches!(kind, Some(EdgeKind::Value(..) | EdgeKind::StateOrder)),
            hugr,
        )
    }

    /// Filter an iterator of node-ports based on the port kind.
    fn filter_edge_kind(
        self,
        predicate: impl Fn(Option<EdgeKind>) -> bool,
        hugr: &impl HugrView<Node = Node>,
    ) -> impl Iterator<Item = (Node, P)> {
        self.filter(move |(n, p)| {
            let kind = HugrView::get_optype(hugr, *n).port_kind(*p);
            predicate(kind)
        })
    }
}

impl<I, P> PortIterator<P> for I
where
    I: Iterator<Item = (Node, P)>,
    P: Into<Port> + Copy,
{
}

/// Returns `true` if the node exists in the graph and is not the entrypoint node.
pub(super) fn check_valid_non_entrypoint<H: HugrView + ?Sized>(hugr: &H, node: H::Node) -> bool {
    hugr.contains_node(node) && node != hugr.entrypoint()
}

/// Returns `true` if the node exists in the graph and is not the module at the hierarchy root.
pub(super) fn check_valid_non_root<H: HugrView + ?Sized>(hugr: &H, node: H::Node) -> bool {
    hugr.contains_node(node) && node != hugr.module_root().node()
}

/// Panic if [`HugrView::contains_node`] fails.
#[track_caller]
pub(super) fn panic_invalid_node<H: HugrView + ?Sized>(hugr: &H, node: H::Node) {
    assert!(hugr.contains_node(node), "Received an invalid node {node}.",);
}

/// Panic if [`check_valid_non_entrypoint`] fails.
#[track_caller]
pub(super) fn panic_invalid_non_entrypoint<H: HugrView + ?Sized>(hugr: &H, node: H::Node) {
    assert!(
        check_valid_non_entrypoint(hugr, node),
        "Received an invalid non-entrypoint node {node}.",
    );
}

/// Panic if [`HugrView::valid_node`] fails.
#[track_caller]
pub(super) fn panic_invalid_port(hugr: &Hugr, node: Node, port: impl Into<Port>) {
    let port = port.into();
    if hugr
        .graph
        .port_index(node.into_portgraph(), port.pg_offset())
        .is_none()
    {
        panic!("Received an invalid {port} for {node} while mutating a HUGR");
    }
}
