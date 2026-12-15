//! Compare the two backends through the public graph operations.
use super::*;
use crate::OutgoingPort;
use crate::builder::{
    DFGBuilder, Dataflow, DataflowHugr, DataflowSubContainer, endo_sig, inout_sig, test,
};
use crate::extension::prelude::bool_t;
use crate::std_extensions::logic::LogicOp;
use petgraph::visit::IntoNeighbors;
use rstest::{fixture, rstest};

/// A value used inside a nested dataflow graph.
#[fixture]
fn nested() -> Hugr {
    let mut outer = DFGBuilder::new(endo_sig([bool_t()])).unwrap();
    let [input] = outer.input_wires_arr();
    let mut inner = outer.dfg_builder(inout_sig([], [bool_t()]), []).unwrap();
    let [negated] = inner
        .add_dataflow_op(LogicOp::Not, [input])
        .unwrap()
        .outputs_arr();
    let [out] = inner.finish_with_outputs([negated]).unwrap().outputs_arr();
    outer.finish_hugr_with_outputs([out]).unwrap()
}

/// Compare the observable graph, allowing for a different order of links at a port.
fn compare(h: &Hugr, n: &Nugr) {
    assert_eq!(h.module_root(), n.module_root());
    assert_eq!(h.entrypoint(), n.entrypoint());
    assert_eq!(h.num_nodes(), n.num_nodes());
    assert_eq!(h.num_edges(), n.num_edges());
    assert!(h.nodes().eq(n.nodes()));
    for v in h.nodes() {
        assert_eq!(h.get_optype(v), n.get_optype(v));
        assert_eq!(h.node_metadata_map(v), n.node_metadata_map(v));
        assert_eq!(h.get_parent(v), n.get_parent(v));
        assert!(h.children(v).eq(n.children(v)));
        assert!(h.all_node_ports(v).eq(n.all_node_ports(v)));
        for p in h.all_node_ports(v) {
            assert!(
                h.linked_ports(v, p)
                    .sorted()
                    .eq(n.linked_ports(v, p).sorted())
            );
        }
        let graph = n.scheduling_graph(v);
        let baseline = h.scheduling_graph(v);
        for c in n.children(v) {
            let local = graph.node_to_pg(c);
            assert_eq!(graph.pg_to_node(local), c);
            assert!(std::ptr::eq(
                graph.local_optype(local).unwrap(),
                n.get_optype(c)
            ));
            assert!(baseline.local_optype(baseline.node_to_pg(c)).is_none());
        }
    }
}

#[rstest]
#[case::cfg(test::simple_cfg_hugr())]
#[case::module(test::simple_module_hugr())]
#[case::calls(test::dfg_calling_defn_decl().0)]
#[case::nested(nested())]
fn roundtrip(#[case] h: Hugr) {
    let n = Nugr::from(h.clone());
    compare(&h, &n);
    n.validate().unwrap();
    assert_eq!(h.mermaid_string(), n.mermaid_string());
    compare(&n.extract_hugr(n.module_root()).0, &n);
}

#[rstest]
fn scheduling(nested: Hugr) {
    let n = Nugr::from(nested);
    let parent = n.entrypoint();
    let [input, output] = n.get_io(parent).unwrap();
    let inner = n.input_neighbours(output).next().unwrap();
    let graph = n.scheduling_graph(parent);
    assert!(
        graph
            .petgraph()
            .neighbors(graph.node_to_pg(input))
            .contains(&graph.node_to_pg(inner))
    );
}

/// Move two linked siblings, with a nested capture, parallel links and a loop.
/// Compare both the whole-region and partial moves with individual set_parent calls.
#[rstest]
#[case(0, true)]
#[case(0, false)]
#[case(2, false)]
#[case(2, true)]
fn batch(mut nested: Hugr, #[case] skip: usize, #[case] empty: bool) {
    let parent = nested.entrypoint();
    let inner = nested.children(parent).nth(2).unwrap();
    let first = nested.children(inner).nth(2).unwrap();
    let second = nested.add_node_after(first, LogicOp::Not);
    nested.connect(first, 0, second, 0);
    nested.connect(first, 0, second, 0);
    nested.connect(second, 0, second, 0);
    let target = if empty {
        nested.add_node_after(inner, nested.get_optype(inner).clone())
    } else {
        parent
    };
    let mut n = Nugr::from(nested.clone());
    let old = n.scheduling_graph(inner).into_node_map();
    let local = old.to_portgraph(first);
    for ch in nested.children(inner).skip(skip).collect_vec() {
        nested.set_parent(ch, target);
    }
    n.move_children(inner, target, skip);
    compare(&nested, &n);
    assert_eq!(old.from_portgraph(local), first);
    n.move_children(inner, target, skip);
    n.move_children(target, target, 1);
    compare(&nested, &n);
}

/// Move a connected node across the boundary, then reuse the vacated slot.
#[rstest]
fn reparent(mut nested: Hugr) {
    let mut n = Nugr::from(nested.clone());
    let parent = n.entrypoint();
    let [input, output] = n.get_io(parent).unwrap();
    let inner = n.input_neighbours(output).next().unwrap();
    let op = n.output_neighbours(input).next().unwrap();
    fn edit(h: &mut impl HugrMut<Node = Node>, parent: Node, op: Node, input: Node, inner: Node) {
        h.set_metadata_any(op, "tag", 42);
        h.set_parent(op, parent);
        let tmp = h.add_node_with_parent(inner, h.get_optype(op).clone());
        h.connect(input, 0, tmp, 0);
        h.insert_ports(input, Direction::Outgoing, 0, 2);
        h.disconnect_edge(input, 2, tmp, 0);
        h.remove_node(tmp);
    }
    edit(&mut nested, parent, op, input, inner);
    edit(&mut n, parent, op, input, inner);
    compare(&nested, &n);
    n.set_parent(op, inner);
    nested.set_parent(op, inner);
    compare(&nested, &n);
}

/// Inline a nested region with a captured value, leaving holes in the node table.
#[rstest]
fn inline(mut nested: Hugr) {
    use crate::hugr::patch::inline_dfg::InlineDFG;
    use crate::ops::handle::DfgID;

    let mut n = Nugr::from(nested.clone());
    let inner = n.children(n.entrypoint()).nth(2).unwrap();
    let old = n.scheduling_graph(inner).into_node_map();
    let op = n.children(inner).nth(2).unwrap();
    let local = old.to_portgraph(op);
    nested.apply_patch(InlineDFG(DfgID::from(inner))).unwrap();
    n.apply_patch(InlineDFG(DfgID::from(inner))).unwrap();
    assert_eq!(old.from_portgraph(local), op);
    assert_eq!(old.to_portgraph(op), local);
    n.validate().unwrap();
    compare(&nested, &n);
    compare(&nested, &Nugr::from(nested.clone()));
    compare(&n.to_hugr(), &n);
}

/// A local link can share a port with several external links.
#[rstest]
fn fanout(nested: Hugr) {
    let initial_edges = nested.num_edges();
    let mut n = Nugr::from(nested);
    let parent = n.entrypoint();
    let [input, _] = n.get_io(parent).unwrap();
    let target = n.output_neighbours(input).next().unwrap();
    let inner = n.get_parent(target).unwrap();
    let op = n.get_optype(target).clone();
    let local = n.add_node_before(inner, op.clone());
    let other = n.add_node_after(target, op);
    n.connect(input, 0, local, 0);
    n.connect(input, 0, other, 0);
    n.connect(input, 0, other, 0);
    assert_eq!(n.linked_inputs(input, 0).count(), 4);
    n.disconnect_edge(input, 0, other, 0);
    assert_eq!(n.linked_inputs(input, 0).count(), 2);
    assert_eq!(n.input_neighbours(other).count(), 0);
    n.move_before_sibling(other, local);
    n.connect(input, 0, other, 0);
    n.disconnect(input, OutgoingPort::from(0));
    assert_eq!(n.input_neighbours(target).count(), 0);
    assert_eq!(n.num_edges(), initial_edges - 1);
    n.remove_node(local);
    n.remove_node(other);
    n.connect(input, 0, target, 0);
    n.validate().unwrap();
}

/// Inlining a function must keep references to callees outside its body.
#[rstest]
fn copy_calls() {
    let (h, _, _) = test::dfg_calling_defn_decl();
    let mut n = Nugr::from(h);
    let root = n.entrypoint();
    let copy = n.copy_descendants(root, root, None);
    let mut calls = 0;
    for (old, new) in copy {
        if n.get_optype(old).as_call().is_some() {
            calls += 1;
            assert_eq!(n.static_source(new), n.static_source(old));
        }
    }
    assert_eq!(calls, 2);
}

/// Errors must leave the destination usable, including its free slots.
#[rstest]
fn forest(mut nested: Hugr) {
    let function = nested.get_parent(nested.entrypoint()).unwrap();
    nested.set_entrypoint(function);
    let mut n = Nugr::default();
    let root = n.module_root();
    let ep = nested.entrypoint();
    let [input, _] = nested.get_io(ep).unwrap();
    assert!(
        n.insert_forest(nested.clone(), [(ep, root), (input, root)])
            .is_err()
    );
    assert!(
        n.insert_view_forest(&nested, [ep, ep].into_iter(), [(ep, root)])
            .is_err()
    );
    assert_eq!(n.num_nodes(), 1);
    let inserted = n.insert_from_view(root, &nested);
    n.validate().unwrap();
    let copy = n.copy_descendants(root, root, None);
    let first = inserted.inserted_entrypoint;
    assert_eq!(n.children(root).collect_vec(), [first, copy[&first]]);
    n.remove_subtree(first);
    n.validate().unwrap();
    n.remove_subtree(copy[&first]);
    assert_eq!(n.num_nodes(), 1);
    assert_eq!(n.num_edges(), 0);
    n.insert_forest(nested, [(ep, root)]).unwrap();
    n.validate().unwrap();
}
