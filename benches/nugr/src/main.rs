//! Compare the two representations through the same downstream consumers.
//! See NUGR.md for the inputs and invocation.

use std::{env, fs, hint::black_box, rc::Rc, time::Instant};

use anyhow::{Result, ensure};
use hugr::{
    Hugr, HugrView, Node, Nugr,
    builder::{Dataflow, DataflowSubContainer, HugrBuilder, ModuleBuilder, endo_sig},
    extension::prelude::{ConstUsize, qb_t},
    hugr::hugrmut::HugrMut,
    llvm::{
        CodegenExtsBuilder,
        emit::{EmitDebugInfo, EmitHugr, Namer},
        extension::int::IntCodegenExtension,
        inkwell::{context::Context, module::Module},
        utils::fat::FatExt,
    },
    ops::{OpTag, OpTrait},
    std_extensions::collections::{
        array::ArrayKind,
        borrow_array::{BArrayOpBuilder, BorrowArray},
    },
};
use petgraph::visit::{Topo, Walker};
use tket::{
    llvm::{global_phase::GlobalPhaseCodegenExtension, rotation::RotationCodegenExtension},
    passes::{BorrowSquashPass, ComposablePass},
};
use tket_qsystem::{
    QSystemLLVMPass, QSystemPlatform, QSystemRebasePass,
    extension::REGISTRY,
    llvm::{
        futures::FuturesCodegenExtension, prelude::QISPreludeCodegen,
        qsystem::QSystemCodegenExtension,
    },
};

#[cfg(feature = "peak_alloc")]
#[global_allocator]
static HEAP: peak_alloc::PeakAlloc = peak_alloc::PeakAlloc;

/// Hold the total number of borrows fixed while varying the size of a region.
fn borrows(functions: usize) -> Result<Hugr> {
    let mut builder = ModuleBuilder::new();
    for i in 0..functions {
        let mut f =
            builder.define_function(format!("f{i}"), endo_sig([BorrowArray::ty(3, qb_t())]))?;
        let [mut array] = f.input_wires_arr();
        for _ in 0..(1024 / functions) {
            let idx = f.add_load_value(ConstUsize::new(1));
            let (rest, q) = f.add_borrow_array_borrow(qb_t(), 3, array, idx)?;
            array = f.add_borrow_array_return(qb_t(), 3, rest, idx, q)?;
        }
        f.finish_with_outputs([array])?;
    }
    Ok(builder.finish_hugr()?)
}

/// Schedule each dataflow region and inspect the operations as the emitter does.
fn traverse(h: &impl HugrView<Node = Node>) -> usize {
    schedule::<false>(h)
}

/// Compare direct operation access with a round trip through the global handle.
fn schedule<const LOCAL: bool>(h: &impl HugrView<Node = Node>) -> usize {
    let mut count = 0;
    for parent in h
        .nodes()
        .filter(|&n| OpTag::DataflowParent.is_superset(h.get_optype(n).tag()))
    {
        let graph = h.scheduling_graph(parent);
        for local in Topo::new(graph.petgraph()).iter(graph.petgraph()) {
            let op = if LOCAL {
                graph
                    .local_optype(local)
                    .expect("missing local operation table")
            } else {
                h.get_optype(graph.pg_to_node(local))
            };
            black_box(op.tag());
            count += 1;
        }
    }
    count
}

/// Use the same LLVM extensions and naming policy on both representations.
fn emit<'c, H: HugrView<Node = Node> + Default + 'static>(
    context: &'c Context,
    h: &H,
    local: bool,
) -> Result<Module<'c>> {
    let exts = CodegenExtsBuilder::default()
        .add_prelude_extensions(QISPreludeCodegen)
        .add_extension(IntCodegenExtension::new(QISPreludeCodegen))
        .add_math_extensions()
        .add_conversion_extensions()
        .add_logic_extensions()
        .add_default_array_extensions()
        .add_default_borrow_array_extensions(QISPreludeCodegen)
        .add_default_static_array_extensions()
        .add_extension(FuturesCodegenExtension)
        .add_extension(QSystemCodegenExtension::new(
            QSystemPlatform::Helios,
            QISPreludeCodegen,
        ))
        .add_extension(RotationCodegenExtension::new(QISPreludeCodegen))
        .add_extension(GlobalPhaseCodegenExtension)
        .finish();
    let emitter = EmitHugr::new(
        context,
        context.create_module("bench"),
        Rc::new(Namer::default()),
        Rc::new(exts),
    )
    .with_local_ops(local);
    let root = h.try_fat(h.module_root()).unwrap();
    Ok(emitter
        .emit_module(root, EmitDebugInfo::Exclude)?
        .finish()
        .0)
}

/// Apply a rewrite that exercises the relevant input. Check that the synthetic
/// workloads actually elide return/borrow pairs.
fn rewrite<H: HugrMut<Node = Node> + 'static>(h: &mut H, guppy: bool) -> Result<()> {
    if guppy {
        QSystemRebasePass::defaults(QSystemPlatform::Helios).run(h)?;
        QSystemLLVMPass::default().run(h)?;
    } else {
        ensure!(!BorrowSquashPass::default().run(h)?.is_empty());
    }
    Ok(())
}

/// Report the sibling graph sizes and edges crossing their boundaries.
fn describe(h: &impl HugrView<Node = Node>) {
    let mut sizes = h
        .nodes()
        .map(|n| h.children(n).count())
        .filter(|&n| n > 0)
        .collect::<Vec<_>>();
    sizes.sort_unstable();
    let external = h
        .nodes()
        .map(|n| {
            h.output_neighbours(n)
                .filter(|&m| h.get_parent(n) != h.get_parent(m))
                .count()
        })
        .sum::<usize>();
    println!(
        "nodes={} regions={} min/median/max={}/{}/{} external={}/{}",
        h.num_nodes(),
        sizes.len(),
        sizes[0],
        sizes[sizes.len() / 2],
        sizes.last().unwrap(),
        external,
        h.num_edges()
    );
}

/// Validate both graphs and compare their emitted IR outside the timed runs.
fn check(mut h: Hugr, guppy: bool) -> Result<()> {
    let mut n = Nugr::from(h.clone());
    describe(&h);
    h.validate()?;
    n.validate()?;
    ensure!(traverse(&h) == traverse(&n));
    ensure!(traverse(&n) == schedule::<true>(&n));
    rewrite(&mut h, guppy)?;
    rewrite(&mut n, guppy)?;
    describe(&h);
    h.validate()?;
    n.validate()?;
    ensure!(h.num_nodes() == n.num_nodes() && h.num_edges() == n.num_edges());
    ensure!(traverse(&h) == traverse(&n));
    ensure!(traverse(&n) == schedule::<true>(&n));
    let a = Context::create();
    let b = Context::create();
    let left = emit(&a, &h, false)?;
    let right = emit(&b, &n, false)?;
    let c = Context::create();
    let local = emit(&c, &n, true)?;
    local.verify().map_err(|e| anyhow::anyhow!(e.to_string()))?;
    ensure!(
        right.print_to_string() == local.print_to_string(),
        "region dispatch changed LLVM IR"
    );
    for m in [&left, &right] {
        m.verify().map_err(|e| anyhow::anyhow!(e.to_string()))?;
    }
    if left.print_to_string() != right.print_to_string() {
        // LLVM names temporaries and private functions after HUGR node IDs.
        // New nodes may get different IDs after a rewrite.
        strip_names(&left)?;
        strip_names(&right)?;
        ensure!(
            left.print_to_string() == right.print_to_string(),
            "LLVM modules differ"
        );
        println!("LLVM IR identical after stripping local names");
    } else {
        println!("LLVM IR identical");
    }
    Ok(())
}

/// Compare IR modulo private symbol names, leaving external symbols intact.
fn strip_names(module: &Module<'_>) -> Result<()> {
    use hugr::llvm::inkwell::{
        passes::PassBuilderOptions,
        targets::{Target, TargetMachine, TargetMachineOptions},
    };

    Target::initialize_native(&Default::default()).map_err(anyhow::Error::msg)?;
    let triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&triple).map_err(|e| anyhow::anyhow!(e.to_string()))?;
    let machine = target
        .create_target_machine_from_options(&triple, TargetMachineOptions::default())
        .ok_or_else(|| anyhow::anyhow!("missing native target"))?;
    module
        .run_passes("strip", &machine, PassBuilderOptions::create())
        .map_err(|e| anyhow::anyhow!(e.to_string()))
}

/// Return elapsed nanoseconds and, in the instrumented build, peak live bytes.
fn measure<T>(f: impl FnOnce() -> T) -> (T, u128, usize) {
    #[cfg(feature = "peak_alloc")]
    HEAP.reset_peak_usage();
    let start = Instant::now();
    let output = black_box(f());
    let elapsed = start.elapsed().as_nanos();
    #[cfg(feature = "peak_alloc")]
    let peak = HEAP.peak_usage();
    #[cfg(not(feature = "peak_alloc"))]
    let peak = 0;
    (output, elapsed, peak)
}

/// Each sample starts with a fresh graph, so that copying a shared table on
/// the first mutation does not affect the result.
fn sample<H: HugrMut<Node = Node> + From<Hugr> + Default + 'static>(
    mut h: Hugr,
    guppy: bool,
    canonical: bool,
) -> Result<[u128; 8]> {
    let canon = if canonical {
        measure(|| h.canonicalize_nodes(|_, _| {})).1
    } else {
        0
    };
    let (mut graph, convert, _) = measure(|| H::from(h));
    let (_, before, _) = measure(|| traverse(&graph));
    let (result, pass, peak) = measure(|| rewrite(&mut graph, guppy));
    result?;
    let (_, after, _) = measure(|| traverse(&graph));
    let context = Context::create();
    let (module, llvm, llvm_peak) = measure(|| emit(&context, &graph, false));
    module?;
    Ok([
        canon,
        convert,
        before,
        pass,
        after,
        llvm,
        peak as u128,
        llvm_peak as u128,
    ])
}

/// Replay the same topological order without timing schedule construction.
/// Average 32 walks to amortise the timer on small inputs.
fn lookup_times(n: &Nugr, order: [usize; 2]) -> [u128; 2] {
    let regions = n
        .nodes()
        .filter(|&p| OpTag::DataflowParent.is_superset(n.get_optype(p).tag()))
        .map(|p| {
            let graph = n.scheduling_graph(p);
            let nodes = Topo::new(graph.petgraph())
                .iter(graph.petgraph())
                .collect::<Vec<_>>();
            (graph, nodes)
        })
        .collect::<Vec<_>>();
    let mut times = [0; 2];
    for i in order {
        times[i] = measure(|| {
            for _ in 0..32 {
                for (graph, nodes) in &regions {
                    for &id in nodes {
                        let op = if i == 0 {
                            n.get_optype(graph.pg_to_node(id))
                        } else {
                            graph.local_optype(id).unwrap()
                        };
                        black_box(op.tag());
                    }
                }
            }
        })
        .1 / 32;
    }
    times
}

/// Measure both access paths on the same graph. Alternate their order to
/// share the cost of warming caches. Each emission gets a fresh LLVM context.
fn compare_regions(mut n: Nugr, guppy: bool, reverse: bool) -> Result<[u128; 8]> {
    let order = if reverse { [1, 0] } else { [0, 1] };
    let mut times = [0; 8];
    times[6..].copy_from_slice(&lookup_times(&n, order));
    for stage in [0, 2] {
        for i in order {
            times[stage + i] = if i == 0 {
                measure(|| traverse(&n)).1
            } else {
                measure(|| schedule::<true>(&n)).1
            };
        }
        if stage == 0 {
            rewrite(&mut n, guppy)?;
        }
    }
    for i in order {
        let context = Context::create();
        let (module, elapsed, _) = measure(|| emit(&context, &n, i == 1));
        module?;
        times[4 + i] = elapsed;
    }
    Ok(times)
}

/// Print paired samples so that the caller can calculate relative timings.
fn region_samples(input: impl Fn() -> Result<Hugr>, guppy: bool, canonical: bool) -> Result<()> {
    println!(
        "before_global,before_local,after_global,after_local,llvm_global,llvm_local,lookup_global,lookup_local"
    );
    for i in 0..=40 {
        let mut h = input()?;
        if canonical {
            h.canonicalize_nodes(|_, _| {});
        }
        let times = compare_regions(h.into(), guppy, i % 2 == 0)?;
        if i != 0 {
            println!("{}", times.map(|t| t.to_string()).join(","));
        }
    }
    Ok(())
}

/// Run one backend per process. The first sample warms the registries.
fn main() -> Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    ensure!(
        (2..=3).contains(&args.len()),
        "usage: nugr-bench check|hugr|nugr|regions flat|many|FILE [canonical]"
    );
    ensure!(
        args.len() == 2 || args[2] == "canonical",
        "expected canonical"
    );
    let canonical = args.len() == 3;
    let guppy = !matches!(args[1].as_str(), "flat" | "many");
    let input = || -> Result<Hugr> {
        match args[1].as_str() {
            "flat" => borrows(1),
            "many" => borrows(128),
            path => Ok(Hugr::load(fs::read(path)?.as_slice(), Some(&REGISTRY))?),
        }
    };
    if args[0] == "regions" {
        return region_samples(input, guppy, canonical);
    }
    if args[0] == "check" {
        let mut h = input()?;
        if canonical {
            h.canonicalize_nodes(|_, _| {});
        }
        return check(h, guppy);
    }
    let run = match args[0].as_str() {
        "hugr" => sample::<Hugr>,
        "nugr" => sample::<Nugr>,
        _ => anyhow::bail!("unknown backend"),
    };
    run(input()?, guppy, canonical)?;
    let mut samples = Vec::new();
    for _ in 0..21 {
        samples.push(run(input()?, guppy, canonical)?);
    }
    println!("median ns: canonical convert before pass after llvm, peak bytes: pass llvm");
    for i in 0..8 {
        samples.sort_unstable_by_key(|s| s[i]);
        print!("{} ", samples[samples.len() / 2][i]);
    }
    println!();
    Ok(())
}
