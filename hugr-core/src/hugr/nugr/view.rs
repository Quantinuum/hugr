//! Translate public handles at the boundary of each sibling graph.

use std::collections::VecDeque;
use std::sync::OnceLock;

use super::*;
use crate::hugr::views::{
    ExtractionResult, SchedulingGraph, panic_invalid_node, render::MermaidFormatter,
};

impl HugrInternals for Nugr {
    type Node = Node;
    type RegionPortgraph<'a> = &'a Graph;
    type RegionPortgraphNodes = RegionNodes;

    fn node_metadata_map(&self, node: Node) -> &NodeMetadataMap {
        static EMPTY: OnceLock<NodeMetadataMap> = OnceLock::new();
        panic_invalid_node(self, node);
        self.metadata
            .get(node.into_portgraph())
            .as_ref()
            .unwrap_or_else(|| EMPTY.get_or_init(Default::default))
    }
}

impl HugrView for Nugr {
    fn entrypoint(&self) -> Node {
        self.entrypoint
    }

    fn module_root(&self) -> Node {
        self.root
    }

    fn contains_node(&self, node: Node) -> bool {
        self.locations
            .get(node.index())
            .is_some_and(Option::is_some)
    }

    fn get_parent(&self, node: Node) -> Option<Node> {
        self.locations.get(node.index())?.as_ref()?.parent
    }

    fn get_optype(&self, node: Node) -> &OpType {
        let (region, local) = self.resolve(node);
        &region.ops[local.index() - 1]
    }

    fn num_nodes(&self) -> usize {
        self.locations.len() - self.free.len()
    }

    fn num_edges(&self) -> usize {
        self.regions
            .iter()
            .filter_map(Option::as_deref)
            .chain([&self.detached])
            .map(|r| {
                let outgoing = r
                    .external
                    .iter()
                    .filter(|((_, p), _)| p.direction() == Direction::Outgoing)
                    .map(|(_, links)| links.len())
                    .sum::<usize>();
                r.graph.link_count() + outgoing
            })
            .sum()
    }

    fn num_ports(&self, node: Node, dir: Direction) -> usize {
        let (region, local) = self.resolve(node);
        region.graph.num_ports(local, dir)
    }

    fn nodes(&self) -> impl Iterator<Item = Node> + Clone {
        self.locations
            .iter()
            .enumerate()
            .filter_map(|(i, loc)| loc.map(|_| Node::from(Local::new(i))))
    }

    fn node_ports(&self, node: Node, dir: Direction) -> impl Iterator<Item = Port> + Clone {
        let (region, local) = self.resolve(node);
        region.graph.port_offsets(local, dir).map_into()
    }

    fn all_node_ports(&self, node: Node) -> impl Iterator<Item = Port> + Clone {
        let (region, local) = self.resolve(node);
        region.graph.all_port_offsets(local).map_into()
    }

    fn linked_ports(
        &self,
        node: Node,
        port: impl Into<Port>,
    ) -> impl Iterator<Item = Endpoint> + Clone {
        let port = port.into();
        let (region, local) = self.resolve(node);
        let graph = &region.graph;
        let index = graph.port_index(local, port.pg_offset()).unwrap();
        graph
            .port_links(index)
            .map(move |(_, link)| {
                let p = link.port();
                (
                    region.global(graph.port_node(p).unwrap()),
                    graph.port_offset(p).unwrap().into(),
                )
            })
            .chain(
                region
                    .external
                    .get(&(node, port))
                    .into_iter()
                    .flatten()
                    .copied(),
            )
    }

    fn node_connections(&self, node: Node, other: Node) -> impl Iterator<Item = [Port; 2]> + Clone {
        self.node_ports(node, Direction::Outgoing)
            .flat_map(move |p| {
                self.linked_ports(node, p)
                    .filter_map(move |(n, q)| (n == other).then_some([p, q]))
            })
    }

    fn children(&self, node: Node) -> impl DoubleEndedIterator<Item = Node> + Clone {
        let region = self.region(Some(node));
        region
            .order
            .children(Local::new(0))
            .map(|i| region.global(i))
    }

    fn descendants(&self, node: Node) -> impl Iterator<Item = Node> + Clone {
        let mut queue = VecDeque::from([node]);
        std::iter::from_fn(move || {
            let next = queue.pop_front()?;
            queue.extend(self.children(next));
            Some(next)
        })
    }

    fn neighbours(&self, node: Node, dir: Direction) -> impl Iterator<Item = Node> + Clone {
        self.node_ports(node, dir)
            .flat_map(move |port| self.linked_ports(node, port).map(|(n, _)| n))
    }

    fn all_neighbours(&self, node: Node) -> impl Iterator<Item = Node> + Clone {
        self.input_neighbours(node)
            .filter(move |&n| n != node)
            .chain(self.output_neighbours(node))
    }

    fn extensions(&self) -> &ExtensionRegistry {
        &self.extensions
    }

    fn scheduling_graph(&self, parent: Node) -> SchedulingGraph<'_, Self> {
        let region = self.region(Some(parent));
        let view = portgraph::view::FlatRegion::new_without_root(
            &region.graph,
            &region.order,
            Local::new(0),
        );
        let map = RegionNodes {
            locations: Arc::clone(&self.locations),
            globals: Arc::clone(&region.globals),
        };
        let producers = region
            .external
            .keys()
            .filter_map(|&(node, port)| (port.direction() == Direction::Outgoing).then_some(node))
            .dedup();
        SchedulingGraph::from_region(self, parent, view, map, producers).with_local_ops(&region.ops)
    }

    fn mermaid_string_with_formatter(&self, formatter: MermaidFormatter<Self>) -> String {
        let h = self.to_hugr();
        h.mermaid_string_with_formatter(formatter.with_hugr(&h))
    }

    #[allow(deprecated)]
    fn dot_string(&self) -> String {
        self.to_hugr().dot_string()
    }

    fn extract_hugr(&self, target: Node) -> (Hugr, impl ExtractionResult<Node> + 'static) {
        self.to_hugr().extract_with_map(target)
    }
}
