//! Time the stages of tket 0.23.2's default Normalize pipeline in order.
//! See NUGR.md for the inputs and how to compare the paired measurements.

use anyhow::{Result, ensure};
use hugr::{Hugr, HugrView, Node, Nugr, hugr::hugrmut::HugrMut};
use std::{env, fs, time::Instant};
use tket::passes::{
    BorrowSquashPass, ComposablePass, ConstantFoldPass, InlineDFGsPass, InlineFunctionsPass,
    ModifierResolverPass, Normalize, NormalizeCFGPass, PassScope, RedundantOrderEdgesPass,
    RemoveDeadFuncsPass, UntuplePass, WithScope,
};
use tket_qsystem::extension::REGISTRY;

const STAGES: [&str; 9] = [
    "cfg",
    "modifiers",
    "functions",
    "dead_funcs",
    "dfgs",
    "untuple",
    "fold",
    "borrows",
    "order",
];

/// Keep the graph live across passes. Take timestamps without inspecting the
/// graph or printing between stages, as both affect the next measurement.
fn profile<H: HugrMut<Node = Node> + 'static>(h: &mut H) -> Result<[u128; 9]> {
    let scope = PassScope::default();
    let mut marks = [Instant::now(); 10];
    NormalizeCFGPass::default()
        .with_scope(scope.clone())
        .run(h)?;
    marks[1] = Instant::now();
    ModifierResolverPass::default()
        .with_scope(scope.clone())
        .run(h)?;
    marks[2] = Instant::now();
    InlineFunctionsPass::default_with_scope(scope.clone())
        .with_heuristic(Default::default())
        .run(h)?;
    marks[3] = Instant::now();
    RemoveDeadFuncsPass::default()
        .with_scope(scope.clone())
        .run(h)?;
    marks[4] = Instant::now();
    InlineDFGsPass::default().with_scope(scope.clone()).run(h)?;
    marks[5] = Instant::now();
    UntuplePass::default_with_scope(scope.clone()).run(h)?;
    marks[6] = Instant::now();
    ConstantFoldPass::default()
        .with_scope(scope.clone())
        .run(h)?;
    marks[7] = Instant::now();
    BorrowSquashPass::default()
        .with_scope(scope.clone())
        .run(h)?;
    marks[8] = Instant::now();
    RedundantOrderEdgesPass::default()
        .with_scope(scope)
        .run(h)?;
    marks[9] = Instant::now();
    Ok(std::array::from_fn(|i| {
        marks[i + 1].duration_since(marks[i]).as_nanos()
    }))
}

/// Compare the operation mix and edge count independently of node numbering.
fn shape(h: &impl HugrView<Node = Node>) -> (usize, Vec<String>) {
    let mut ops = h
        .nodes()
        .map(|n| h.get_optype(n).to_string())
        .collect::<Vec<_>>();
    ops.sort_unstable();
    (h.num_edges(), ops)
}

/// Count links whose endpoints move together in an untimed warm-up.
/// Self-loops stay local even when moving nodes individually.
fn count_batch(h: &Nugr, source: Node, target: Node, skip: usize) -> bool {
    let moved = h
        .children(source)
        .skip(skip)
        .collect::<std::collections::BTreeSet<_>>();
    let internal: usize = moved
        .iter()
        .map(|&n| {
            h.output_neighbours(n)
                .filter(|m| *m != n && moved.contains(m))
                .count()
        })
        .sum();
    let whole = skip == 0 && h.first_child(target).is_none();
    eprintln!("batch,{whole},{},{internal}", moved.len());
    true
}

/// Compare individual moves, bulk moves and Hugr in all six execution orders.
fn bulk(bytes: &[u8], expected: &(usize, Vec<String>)) -> Result<()> {
    let load = || Hugr::load(bytes, Some(&REGISTRY));
    let orders = [
        [0, 1, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
        [1, 0, 2],
        [0, 2, 1],
    ];
    println!("sample,backend,{}", STAGES.join(","));
    for sample in 0..=36 {
        let mut h = load()?;
        let mut single = Nugr::from(load()?);
        single.set_bulk_policy(|_, _, _, _| false);
        let mut batch = Nugr::from(load()?);
        if sample == 0 {
            batch.set_bulk_policy(count_batch);
        }
        let mut times = [[0; 9]; 3];
        for index in orders[sample % orders.len()] {
            times[index] = match index {
                0 => profile(&mut h)?,
                1 => profile(&mut single)?,
                _ => profile(&mut batch)?,
            };
        }
        h.validate()?;
        single.validate()?;
        batch.validate()?;
        ensure!(
            shape(&h) == *expected && shape(&single) == *expected && shape(&batch) == *expected
        );
        if sample > 0 {
            for (name, values) in ["hugr", "single", "bulk"].into_iter().zip(times) {
                println!(
                    "{sample},{name},{}",
                    values.map(|t| t.to_string()).join(",")
                );
            }
        }
    }
    Ok(())
}

/// Alternate the order of the two complete pipelines on fresh inputs.
fn main() -> Result<()> {
    use std::io::Write;
    let path = env::args().nth(1).expect("expected a Guppy envelope");
    let bytes = fs::read(path)?;
    let load = || Hugr::load(bytes.as_slice(), Some(&REGISTRY));
    let mut stock = load()?;
    stock.validate()?;
    Normalize::default().run(&mut stock)?;
    stock.validate()?;
    let expected = shape(&stock);
    drop(stock);
    if env::args().nth(2).as_deref() == Some("bulk") {
        return bulk(&bytes, &expected);
    }
    let mut output = std::io::BufWriter::new(std::io::stdout().lock());
    writeln!(output, "pair,backend,{}", STAGES.join(","))?;
    for pair in 0..=40 {
        let mut h = load()?;
        let mut n = Nugr::from(load()?);
        n.set_bulk_policy(|_, _, _, _| false);
        let (a, b) = if pair % 2 == 1 {
            (profile(&mut h)?, profile(&mut n)?)
        } else {
            let b = profile(&mut n)?;
            (profile(&mut h)?, b)
        };
        h.validate()?;
        n.validate()?;
        ensure!(
            shape(&h) == expected && shape(&n) == expected,
            "output differs from Normalize"
        );
        if pair > 0 {
            for (backend, times) in [("hugr", a), ("nugr", b)] {
                writeln!(
                    output,
                    "{pair},{backend},{}",
                    times.map(|t| t.to_string()).join(",")
                )?;
            }
        }
    }
    Ok(())
}
