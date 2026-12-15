//! Mutations that keep local portgraphs and inter-region links in sync.

use std::collections::{BTreeMap, HashMap};
use std::ops::Range;

use portgraph::{LinkMut, MultiMut, SecondaryMap};

use super::*;
use crate::hugr::hugrmut::{InsertForestError, InsertForestResult, InsertedForest};
use crate::hugr::views::{panic_invalid_node, panic_invalid_non_entrypoint};
use crate::metadata::RawMetadataValue;
use crate::ops::OpTrait;
use crate::types::Substitution;
use crate::{Extension, IncomingPort, OutgoingPort};

impl Nugr {
    /// Reserve a handle before allocating its local storage.
    fn allocate(&mut self) -> Node {
        self.free.pop().unwrap_or_else(|| {
            let id = Local::new(self.locations.len());
            Arc::make_mut(&mut self.locations).push(None);
            self.regions.push(None);
            id.into()
        })
    }

    /// Reconnect an incident edge, regardless of which end moved.
    fn link(&mut self, (node, p): Endpoint, (other, q): Endpoint) {
        match p.direction() {
            Direction::Outgoing => self.connect(node, p.index(), other, q.index()),
            Direction::Incoming => self.connect(other, q.index(), node, p.index()),
        }
    }

    /// Remove all copies of one external link from one endpoint's index.
    fn forget(&mut self, endpoint: Endpoint, other: Endpoint) {
        let parent = self.get_parent(endpoint.0);
        let external = &mut self.region_mut(parent).external;
        if let Some(links) = external.get_mut(&endpoint) {
            links.retain(|&mut target| target != other);
            if links.is_empty() {
                external.remove(&endpoint);
            }
        }
    }

    /// Disconnect each incident edge once, including self-loops.
    fn take_links(&mut self, node: Node) -> Vec<(Port, Endpoint)> {
        let mut links = Vec::new();
        for port in self.all_node_ports(node).collect_vec() {
            links.extend(self.linked_ports(node, port).map(|target| (port, target)));
            self.disconnect(node, port);
        }
        links
    }

    /// Move a node without moving its children. An incident edge can change
    /// representation when either endpoint changes parent.
    fn reparent(&mut self, node: Node, parent: Option<Node>) {
        let Location { parent: old, local } = self.locations[node.index()].unwrap();
        if old == parent {
            let order = &mut self.region_mut(old).order;
            order.detach(local);
            order.push_child(local, Local::new(0)).unwrap();
            return;
        }
        let ports = (self.num_inputs(node), self.num_outputs(node));
        let links = self.take_links(node);
        let op = self.region_mut(old).remove(local);
        self.place(node, parent, op, ports.0, ports.1);
        for (port, target) in links {
            self.link((node, port), target);
        }
    }

    /// Move a suffix of siblings, saving each link before removing its first
    /// endpoint. Defer reconnection until all endpoints have their final homes.
    fn move_suffix(&mut self, source: Node, target: Node, skip: usize) {
        let children = self.children(source).skip(skip).collect_vec();
        let mut links = Vec::new();
        for node in children {
            let local = self.locations[node.index()].unwrap().local;
            let region = self.region_mut(Some(source));
            let graph = &region.graph;
            let ports = (graph.num_inputs(local), graph.num_outputs(local));
            for (p, q) in graph.all_links(local) {
                let other = region.global(graph.port_node(q.port()).unwrap());
                let p = graph.port_offset(p.port()).unwrap().into();
                let q = graph.port_offset(q.port()).unwrap().into();
                links.push(((node, p), (other, q)));
            }
            // External links are indexed at both ends. The other end may
            // already be in the destination, making this link local.
            let boundary = links.len();
            if !region.external.is_empty() {
                for port in graph.all_port_offsets(local) {
                    let endpoint = (node, port.into());
                    if let Some(others) = region.external.remove(&endpoint) {
                        links.extend(others.into_iter().map(|other| (endpoint, other)));
                    }
                }
            }
            let op = region.remove(local);
            for &(endpoint, other) in &links[boundary..] {
                self.forget(other, endpoint);
            }
            self.place(node, Some(target), op, ports.0, ports.1);
        }
        for (endpoint, other) in links {
            self.link(endpoint, other);
        }
    }

    /// Reorder siblings after moving the node into the target region.
    fn position(&mut self, node: Node, sibling: Node, before: bool) {
        let Location {
            parent,
            local: relative,
        } = self.locations[sibling.index()].unwrap();
        assert_ne!(node, sibling);
        if self.get_parent(node) != parent {
            self.reparent(node, parent);
        }
        let local = self.locations[node.index()].unwrap().local;
        let order = &mut self.region_mut(parent).order;
        order.detach(local);
        if before {
            order.insert_before(local, relative).unwrap();
        } else {
            order.insert_after(local, relative).unwrap();
        }
    }

    /// Check the offset even when the edge will bypass the local portgraph.
    fn check_port(&self, node: Node, port: impl Into<Port>) {
        let p = port.into();
        assert!(
            p.index() < self.num_ports(node, p.direction()),
            "Invalid port {p} on {node}"
        );
    }
}

impl HugrMutInternals for Nugr {
    fn set_module_root(&mut self, root: Node) {
        self.reparent(root, None);
        self.root = root;
    }

    fn set_num_ports(&mut self, node: Node, incoming: usize, outgoing: usize) {
        for (dir, count) in [
            (Direction::Incoming, incoming),
            (Direction::Outgoing, outgoing),
        ] {
            for i in count..self.num_ports(node, dir) {
                self.disconnect(node, Port::new(dir, i));
            }
        }
        let loc = self.locations[node.index()].unwrap();
        self.region_mut(loc.parent)
            .graph
            .set_num_ports(loc.local, incoming, outgoing, |_, _| {});
    }

    fn add_ports(&mut self, node: Node, direction: Direction, amount: isize) -> Range<usize> {
        let old = self.num_ports(node, direction);
        let new = old.saturating_add_signed(amount);
        match direction {
            Direction::Incoming => self.set_num_ports(node, new, self.num_outputs(node)),
            Direction::Outgoing => self.set_num_ports(node, self.num_inputs(node), new),
        }
        old..new
    }

    fn insert_ports(
        &mut self,
        node: Node,
        direction: Direction,
        index: usize,
        amount: usize,
    ) -> Range<usize> {
        let old = self.num_ports(node, direction);
        self.add_ports(node, direction, amount as isize);
        for i in (index..old).rev() {
            let port = Port::new(direction, i);
            let links = self.linked_ports(node, port).collect_vec();
            self.disconnect(node, port);
            for target in links {
                self.link((node, Port::new(direction, i + amount)), target);
            }
        }
        index..index + amount
    }

    fn set_parent(&mut self, node: Node, parent: Node) {
        panic_invalid_node(self, parent);
        self.reparent(node, Some(parent));
    }

    fn move_children(&mut self, source: Node, target: Node, skip: usize) {
        panic_invalid_node(self, source);
        panic_invalid_node(self, target);
        if source == target || self.first_child(source).is_none() {
            return;
        }
        if !(self.bulk_policy)(self, source, target, skip) {
            for child in self.children(source).skip(skip).collect_vec() {
                self.set_parent(child, target);
            }
        } else if skip == 0 && self.first_child(target).is_none() {
            // Local indices, sibling order and external endpoints stay valid.
            // Only the parent recorded in the global table changes.
            let region = self.regions[source.index()].take().unwrap();
            let locations = Arc::make_mut(&mut self.locations);
            for child in region.order.children(Local::new(0)) {
                let node = region.global(child);
                locations[node.index()].as_mut().unwrap().parent = Some(target);
            }
            self.regions[target.index()] = Some(region);
        } else {
            self.move_suffix(source, target, skip);
        }
    }

    fn move_after_sibling(&mut self, node: Node, after: Node) {
        panic_invalid_non_entrypoint(self, node);
        panic_invalid_non_entrypoint(self, after);
        self.position(node, after, false);
    }

    fn move_before_sibling(&mut self, node: Node, before: Node) {
        panic_invalid_non_entrypoint(self, node);
        panic_invalid_non_entrypoint(self, before);
        self.position(node, before, true);
    }

    fn replace_op(&mut self, node: Node, op: impl Into<OpType>) -> OpType {
        std::mem::replace(self.optype_mut(node), op.into())
    }

    fn optype_mut(&mut self, node: Node) -> &mut OpType {
        let loc = self.locations[node.index()].unwrap();
        &mut self.region_mut(loc.parent).ops[loc.local.index() - 1]
    }

    fn node_metadata_map_mut(&mut self, node: Node) -> &mut NodeMetadataMap {
        panic_invalid_node(self, node);
        self.metadata[node.into_portgraph()].get_or_insert_with(Default::default)
    }

    fn extensions_mut(&mut self) -> &mut ExtensionRegistry {
        &mut self.extensions
    }
}

impl HugrMut for Nugr {
    fn set_entrypoint(&mut self, root: Node) {
        panic_invalid_node(self, root);
        self.entrypoint = root;
    }

    fn get_metadata_any_mut(&mut self, node: Node, key: impl AsRef<str>) -> &mut RawMetadataValue {
        self.node_metadata_map_mut(node)
            .entry(key.as_ref())
            .or_insert(serde_json::Value::Null)
    }

    fn set_metadata_any(
        &mut self,
        node: Node,
        key: impl AsRef<str>,
        metadata: impl Into<RawMetadataValue>,
    ) {
        *self.get_metadata_any_mut(node, key) = metadata.into();
    }

    fn remove_metadata_any(&mut self, node: Node, key: impl AsRef<str>) {
        self.node_metadata_map_mut(node).remove(key.as_ref());
    }

    fn add_node_with_parent(&mut self, parent: Node, op: impl Into<OpType>) -> Node {
        panic_invalid_node(self, parent);
        let op = op.into();
        let node = self.allocate();
        let ports = (op.input_count(), op.output_count());
        self.place(node, Some(parent), op, ports.0, ports.1);
        node
    }

    fn add_node_before(&mut self, sibling: Node, op: impl Into<OpType>) -> Node {
        let node = self.add_node_with_parent(self.get_parent(sibling).unwrap(), op);
        self.position(node, sibling, true);
        node
    }

    fn add_node_after(&mut self, sibling: Node, op: impl Into<OpType>) -> Node {
        let node = self.add_node_with_parent(self.get_parent(sibling).unwrap(), op);
        self.position(node, sibling, false);
        node
    }

    fn remove_node(&mut self, node: Node) -> OpType {
        panic_invalid_non_entrypoint(self, node);
        for child in self.children(node).collect_vec() {
            self.reparent(child, None);
        }
        self.regions[node.index()] = None;
        let (region, _) = self.resolve(node);
        if !region.external.is_empty() {
            let ports = self
                .all_node_ports(node)
                .filter(|&p| region.external.contains_key(&(node, p)))
                .collect_vec();
            for port in ports {
                self.disconnect(node, port);
            }
        }
        self.metadata.remove(node.into_portgraph());
        self.free.push(node);
        let loc = Arc::make_mut(&mut self.locations)[node.index()]
            .take()
            .unwrap();
        self.region_mut(loc.parent).remove(loc.local)
    }

    fn remove_subtree(&mut self, node: Node) {
        let nodes = self.descendants(node).collect_vec();
        assert!(!nodes.contains(&self.entrypoint));
        for n in nodes.into_iter().rev() {
            self.remove_node(n);
        }
    }

    fn connect(
        &mut self,
        src: Node,
        src_port: impl Into<OutgoingPort>,
        dst: Node,
        dst_port: impl Into<IncomingPort>,
    ) {
        let (p, q) = (src_port.into(), dst_port.into());
        let a = self.locations[src.index()].unwrap();
        let b = self.locations[dst.index()].unwrap();
        if a.parent == b.parent {
            self.region_mut(a.parent)
                .graph
                .link_nodes(a.local, p.index(), b.local, q.index())
                .unwrap();
        } else {
            self.check_port(src, p);
            self.check_port(dst, q);
            let (x, y) = ((src, p.into()), (dst, q.into()));
            self.region_mut(a.parent)
                .external
                .entry(x)
                .or_default()
                .push(y);
            self.region_mut(b.parent)
                .external
                .entry(y)
                .or_default()
                .push(x);
        }
    }

    fn disconnect(&mut self, node: Node, port: impl Into<Port>) {
        let port = port.into();
        let loc = self.locations[node.index()].unwrap();
        let region = self.region_mut(loc.parent);
        let graph = &mut region.graph;
        graph.unlink_port(graph.port_index(loc.local, port.pg_offset()).unwrap());
        if let Some(links) = region.external.remove(&(node, port)) {
            for target in links {
                self.forget(target, (node, port));
            }
        }
    }

    fn disconnect_edge(
        &mut self,
        src: Node,
        src_port: impl Into<OutgoingPort>,
        dst: Node,
        dst_port: impl Into<IncomingPort>,
    ) {
        let (p, q) = (src_port.into(), dst_port.into());
        let a = self.locations[src.index()].unwrap();
        let b = self.locations[dst.index()].unwrap();
        if a.parent == b.parent {
            let graph = &mut self.region_mut(a.parent).graph;
            let source = graph.output(a.local, p.index()).unwrap();
            let target = graph.input(b.local, q.index()).unwrap();
            let links = graph
                .port_links(source)
                .filter(|(_, t)| t.port() == target)
                .collect_vec();
            for (s, _) in links {
                graph.unlink_subport(s);
            }
        } else {
            self.check_port(src, p);
            self.check_port(dst, q);
            let (x, y) = ((src, p.into()), (dst, q.into()));
            self.forget(x, y);
            self.forget(y, x);
        }
    }

    fn add_other_edge(&mut self, src: Node, dst: Node) -> (OutgoingPort, IncomingPort) {
        let p = self.get_optype(src).other_output_port().unwrap();
        let q = self.get_optype(dst).other_input_port().unwrap();
        self.connect(src, p, dst, q);
        (p, q)
    }

    fn insert_forest(
        &mut self,
        other: Hugr,
        root_parents: impl IntoIterator<Item = (Node, Node)>,
    ) -> InsertForestResult<Node, Node> {
        let roots: BTreeMap<_, _> = root_parents.into_iter().collect();
        for &subtree in roots.keys() {
            panic_invalid_node(&other, subtree);
            let mut current = subtree;
            while let Some(parent) = other.get_parent(current) {
                if roots.contains_key(&parent) {
                    return Err(InsertForestError::SubtreeAlreadyCopied { subtree, parent });
                }
                current = parent;
            }
        }
        self.insert_view_forest(
            &other,
            roots.keys().flat_map(|&r| other.descendants(r)),
            roots.iter().map(|(&r, &p)| (r, p)),
        )
    }

    fn insert_view_forest<H: HugrView>(
        &mut self,
        other: &H,
        nodes: impl Iterator<Item = H::Node> + Clone,
        root_parents: impl IntoIterator<Item = (H::Node, Node)>,
    ) -> InsertForestResult<H::Node, Node> {
        let mut node_map = HashMap::new();
        let roots: BTreeMap<_, _> = root_parents.into_iter().collect();
        // Reject duplicate nodes before allocating anything in the target graph.
        for old in nodes.clone() {
            panic_invalid_node(other, old);
            if node_map.insert(old, self.root).is_some() {
                return Err(InsertForestError::DuplicateNode(old));
            }
        }
        for (old, &parent) in &roots {
            assert!(node_map.contains_key(old));
            panic_invalid_node(self, parent);
        }
        for old in nodes.clone() {
            node_map.insert(old, self.allocate());
        }
        for old in nodes.clone() {
            let parent = roots.get(&old).copied().or_else(|| {
                other
                    .get_parent(old)
                    .and_then(|p| node_map.get(&p).copied())
            });
            let new = node_map[&old];
            self.place(
                new,
                parent,
                other.get_optype(old).clone(),
                other.num_inputs(old),
                other.num_outputs(old),
            );
            let meta = other.node_metadata_map(old);
            if !meta.is_empty() {
                self.metadata[new.into_portgraph()] = Some(meta.clone());
            }
        }
        for old in nodes {
            for p in other.node_outputs(old) {
                for (dst, q) in other.linked_inputs(old, p) {
                    if let Some(&target) = node_map.get(&dst) {
                        self.connect(node_map[&old], p, target, q);
                    }
                }
            }
        }
        self.extensions.extend(other.extensions());
        Ok(InsertedForest { node_map })
    }

    fn copy_descendants(
        &mut self,
        root: Node,
        new_parent: Node,
        subst: Option<Substitution>,
    ) -> BTreeMap<Node, Node> {
        let nodes = self.descendants(root).skip(1).collect_vec();
        let mut map = BTreeMap::new();
        for &old in &nodes {
            let parent = self.get_parent(old).unwrap();
            let target = if parent == root {
                new_parent
            } else {
                map[&parent]
            };
            let op = self.get_optype(old);
            let op = match &subst {
                Some(s) => op.substitute(s),
                None => op.clone(),
            };
            let new = self.allocate();
            self.place(
                new,
                Some(target),
                op,
                self.num_inputs(old),
                self.num_outputs(old),
            );
            if let Some(meta) = self.metadata.get(old.into_portgraph()).clone() {
                self.metadata[new.into_portgraph()] = Some(meta);
            }
            map.insert(old, new);
        }
        for old in nodes {
            let links = self
                .node_outputs(old)
                .flat_map(|p| self.linked_inputs(old, p).map(move |(dst, q)| (p, dst, q)))
                .collect_vec();
            for (p, dst, q) in links {
                self.connect(map[&old], p, map.get(&dst).copied().unwrap_or(dst), q);
            }
            // Outputs cover internal links once. Also copy incoming links
            // from outside the subtree, including references to callees.
            let incoming = self
                .node_inputs(old)
                .flat_map(|q| self.linked_outputs(old, q).map(move |(src, p)| (src, p, q)))
                .filter(|(src, _, _)| !map.contains_key(src))
                .collect_vec();
            for (src, p, q) in incoming {
                self.connect(src, p, map[&old], q);
            }
        }
        map
    }

    fn use_extension(&mut self, extension: impl Into<Arc<Extension>>) {
        self.extensions.register(extension);
    }

    fn use_extensions<Reg>(&mut self, registry: impl IntoIterator<Item = Reg>)
    where
        ExtensionRegistry: Extend<Reg>,
    {
        self.extensions.extend(registry);
    }
}
