//! A HUGR with one portgraph per sibling graph.

mod mutate;
#[cfg(test)]
mod tests;
mod view;

use std::sync::{Arc, LazyLock};

use itertools::Itertools;
use portgraph::{
    Hierarchy, LinkView, MultiPortGraph, NodeIndex as Local, PortMut, PortView, UnmanagedDenseMap,
};
use smallvec::SmallVec;
use std::collections::BTreeMap;

use super::internal::{HugrInternals, HugrMutInternals, PortgraphNodeMap};
use super::{Hugr, HugrMut, HugrView, NodeMetadataMap, OpType};
use crate::extension::ExtensionRegistry;
use crate::{Direction, Node, NodeIndex, Port, PortIndex};

type Graph = MultiPortGraph<u32, u32, u32>;
type Endpoint = (Node, Port);

/// An experimental HUGR storing each parent's children in a separate portgraph.
///
/// Convert a [`Hugr`] using [`Nugr::from`]. Existing [`Node`] handles keep their
/// meaning across conversion and reparenting. Only the scheduling graph exposes
/// local indices, which may overlap between regions.
#[derive(Clone, Debug)]
pub struct Nugr {
    root: Node,
    entrypoint: Node,
    locations: Arc<Vec<Option<Location>>>,
    free: Vec<Node>,
    /// Indexed by the parent handle. Leaves need no graph allocation.
    regions: Vec<Option<Box<Region>>>,
    detached: Region,
    bulk_policy: fn(&Nugr, Node, Node, usize) -> bool,
    metadata: UnmanagedDenseMap<Local, Option<NodeMetadataMap>>,
    extensions: ExtensionRegistry,
}

#[derive(Clone, Copy, Debug)]
struct Location {
    parent: Option<Node>,
    local: Local,
}

/// A flat sibling graph. Slot zero anchors the sibling list, so the same
/// hierarchy can be borrowed directly by a portgraph `FlatRegion`.
#[derive(Clone, Debug)]
struct Region {
    graph: Graph,
    order: Hierarchy,
    globals: Arc<Vec<Option<Node>>>,
    ops: Vec<OpType>,
    /// Index both ends in their respective regions. Grouping the keys by node
    /// lets the scheduler visit just the producers of non-local edges.
    external: BTreeMap<Endpoint, SmallVec<[Endpoint; 1]>>,
}

impl Region {
    /// Reserve space for the children, excluding the private root from payloads.
    fn new(children: usize) -> Self {
        let mut graph = Graph::with_capacity(children + 1, 0);
        let root = graph.add_node(0, 0);
        debug_assert_eq!(root, Local::new(0));
        Self {
            graph,
            order: Hierarchy::new(),
            globals: Arc::new(Vec::with_capacity(children)),
            ops: Vec::with_capacity(children),
            external: BTreeMap::new(),
        }
    }

    /// Allocate a local slot. Multiports can leave gaps for internal copy nodes.
    fn insert(&mut self, node: Node, op: OpType, inputs: usize, outputs: usize) -> Local {
        let local = self.graph.add_node(inputs, outputs);
        let globals = Arc::make_mut(&mut self.globals);
        if self.ops.len() < local.index() {
            self.ops.resize_with(local.index(), OpType::default);
            globals.resize(local.index(), None);
        }
        self.ops[local.index() - 1] = op;
        globals[local.index() - 1] = Some(node);
        self.order.push_child(local, Local::new(0)).unwrap();
        local
    }

    /// Release a slot after its inter-region edges have been removed.
    fn remove(&mut self, local: Local) -> OpType {
        self.order.remove(local);
        self.graph.remove_node(local);
        Arc::make_mut(&mut self.globals)[local.index() - 1] = None;
        std::mem::take(&mut self.ops[local.index() - 1])
    }

    /// Look up the public handle of a live local node.
    fn global(&self, local: Local) -> Node {
        self.globals[local.index() - 1].unwrap()
    }
}

/// Snapshot of the index translations retained by a scheduling graph.
///
/// The tables are shared until a mutation changes the set of nodes.
#[derive(Clone, Debug)]
pub struct RegionNodes {
    locations: Arc<Vec<Option<Location>>>,
    globals: Arc<Vec<Option<Node>>>,
}

impl PortgraphNodeMap<Node> for RegionNodes {
    fn to_portgraph(&self, node: Node) -> Local {
        self.locations[node.index()].unwrap().local
    }

    fn from_portgraph(&self, node: Local) -> Node {
        self.globals[node.index() - 1].unwrap()
    }
}

impl Default for Nugr {
    fn default() -> Self {
        Self::from(Hugr::new())
    }
}

impl Nugr {
    /// Select which child moves to batch for the reparenting experiment.
    ///
    /// The predicate receives the graph, source, target and number of children
    /// to skip. Return false to use individual moves. Defaults to batching all.
    #[doc(hidden)]
    pub fn set_bulk_policy(&mut self, policy: fn(&Self, Node, Node, usize) -> bool) {
        self.bulk_policy = policy;
    }

    /// Return the sibling graph for a parent, sharing the empty graph for leaves.
    fn region(&self, parent: Option<Node>) -> &Region {
        static EMPTY: LazyLock<Region> = LazyLock::new(|| Region::new(0));
        match parent {
            None => &self.detached,
            Some(p) => self.regions[p.index()].as_deref().unwrap_or_else(|| &EMPTY),
        }
    }

    /// Allocate the sibling graph on the first insertion.
    fn region_mut(&mut self, parent: Option<Node>) -> &mut Region {
        match parent {
            None => &mut self.detached,
            Some(p) => self.regions[p.index()].get_or_insert_with(|| Box::new(Region::new(0))),
        }
    }

    /// Resolve a global handle once for a local operation.
    fn resolve(&self, node: Node) -> (&Region, Local) {
        let loc = self.locations[node.index()].expect("Invalid node");
        (self.region(loc.parent), loc.local)
    }

    /// Store a node with an already allocated global handle.
    fn place(
        &mut self,
        node: Node,
        parent: Option<Node>,
        op: OpType,
        inputs: usize,
        outputs: usize,
    ) {
        let local = self.region_mut(parent).insert(node, op, inputs, outputs);
        Arc::make_mut(&mut self.locations)[node.index()] = Some(Location { parent, local });
    }

    /// Reconstruct the global indices for the renderers and extraction API.
    fn to_hugr(&self) -> Hugr {
        let mut h = Hugr {
            graph: Graph::new(),
            hierarchy: Hierarchy::new(),
            module_root: self.root.into_portgraph(),
            entrypoint: self.entrypoint.into_portgraph(),
            op_types: Default::default(),
            metadata: self.metadata.clone(),
            extensions: self.extensions.clone(),
        };
        // Reserve holes until every live node has its original index.
        for (i, slot) in self.locations.iter().enumerate() {
            let node = Node::from(Local::new(i));
            if slot.is_some() {
                let id = h
                    .graph
                    .add_node(self.num_inputs(node), self.num_outputs(node));
                h.op_types[id] = self.get_optype(node).clone();
            } else {
                h.graph.add_node(0, 0);
            }
        }
        for &node in &self.free {
            h.graph.remove_node(node.into_portgraph());
        }
        for node in self.nodes() {
            for child in self.children(node) {
                h.hierarchy
                    .push_child(child.into_portgraph(), node.into_portgraph())
                    .unwrap();
            }
            for port in self.node_outputs(node) {
                for (dst, input) in self.linked_inputs(node, port) {
                    h.connect(node, port, dst, input);
                }
            }
        }
        h
    }
}

impl From<Hugr> for Nugr {
    fn from(mut h: Hugr) -> Self {
        let slots = h.nodes().map(|n| n.index() + 1).max().unwrap();
        let mut result = Self {
            root: h.module_root(),
            entrypoint: h.entrypoint(),
            locations: Arc::new(vec![None; slots]),
            free: (0..slots)
                .map(|i| Node::from(Local::new(i)))
                .filter(|&n| !h.contains_node(n))
                .collect(),
            regions: vec![None; slots],
            detached: Region::new(1),
            bulk_policy: |_, _, _, _| true,
            metadata: std::mem::take(&mut h.metadata),
            extensions: std::mem::take(&mut h.extensions),
        };
        // Move the payloads in sibling order, even for a sparsely indexed HUGR.
        for parent in h.graph.nodes_iter() {
            let count = h.hierarchy.child_count(parent);
            if count > 0 {
                result.regions[parent.index()] = Some(Box::new(Region::new(count)));
            }
            let detached = h.hierarchy.parent(parent).is_none().then_some(parent);
            for node in detached.into_iter().chain(h.hierarchy.children(parent)) {
                let op = std::mem::take(&mut h.op_types[node]);
                result.place(
                    node.into(),
                    h.hierarchy.parent(node).map(Into::into),
                    op,
                    h.graph.num_inputs(node),
                    h.graph.num_outputs(node),
                );
            }
        }
        for src in h.nodes() {
            for port in h.node_outputs(src) {
                for (dst, input) in h.linked_inputs(src, port) {
                    result.connect(src, port, dst, input);
                }
            }
        }
        result
    }
}
