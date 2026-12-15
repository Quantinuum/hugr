# Nugr – Non-unified graph representation

Does storing each sibling graph separately make HUGR optimisation and LLVM
lowering faster, or reduce their memory use?

We'll try this in two steps.

1. Implement `Nugr` as a drop-in replacement for `Hugr` in code generic over
   `HugrView` and `HugrMut`. Run the same passes and emitter on both.
2. Keep the Nugr representation and try an API that lets a pass work directly
   on a region. Measure how much of the cost comes from going through the
   existing interface.

The first comparison is the main result for [Hack Week](https://github.com/quantinuum-dev/Hack-Week/issues/105).

**First result.** Keep `Hugr` as the default. With `Nugr`, scheduling and
inspecting the two Guppy programs took 14% less time before rewriting.
We didn't see a consistent saving in the tket passes or LLVM emission.
On the array examples, `BorrowSquashPass` used less memory but took 23–28%
longer. See the [measurements](#results).

**Second result.** Reading tags through local indices saved 74–78% when
replaying an existing schedule. Including scheduling reduced the saving to
about 1% before rewriting. LLVM emission was sensitive to execution order.
Keep local access opt-in. See the [paired results](#paired-results).

## What goes in a region?

Today [`Hugr`](hugr-core/src/hugr.rs) stores all edges in a single
`MultiPortGraph`. A `Hierarchy` records the parent and sibling order of each
node. The graph's node indices also index the tables of operations and metadata.
After a few rewrites, the operations in a function body may be scattered across
the table.

In Nugr, each parent has a separate graph for its immediate children. For example,
a function definition is a node in the module's graph. Its body lives in a
separate graph, which contains the input and output nodes and the operations
in the body. Moving the function moves the definition. Its body can stay where
it is.

We could split just the adjacency structure and keep a single table of
operations. Nugr stores the `OpType`s in each region too, as we want
to measure the effect of accessing these together when traversing the region.
This may cost more for programs with many small regions, as each graph and
operation table has its own allocations and spare capacity.

## First experiment – keep the existing API

[`Nugr`](hugr-core/src/hugr/nugr.rs) implements `HugrView<Node = Node>` and
`HugrMut<Node = Node>`. Use `Nugr::from(hugr)` to move the operations, metadata
and extension registry out of an existing `Hugr` and rebuild the edges. Use
`Nugr::default()` for an empty module. The [LLVM emitter](hugr-llvm/src/emit.rs)
and tket passes can use either representation through the same traits.

Rendering and `extract_hugr` currently build a temporary `Hugr` with matching
node indices. This costs a traversal of the whole graph even for a small
extracted region. The benchmark exercises the traits directly.

### Node identity

Use a HUGR-wide `Node` as the public handle. A pair of region and local node
indices would save a lookup, but moving a node to a different parent would
invalidate handles held by the caller.

Use two dense tables for the conversions.

| Where | Key | Value |
| --- | --- | --- |
| Nugr | `Node` | Containing region and local `portgraph::NodeIndex` |
| Each region | Local `portgraph::NodeIndex` | `Node` |

For example, `get_optype(n)` looks up the location of `n` and indexes the
region's operation table. `neighbours(n, dir)` uses the reverse table to
translate local neighbours back to HUGR nodes. Local indices can overlap
between regions. The two lookups must be inverses for every live operation
in a region, including after removing a node and reusing its slot.

Each region maintains sibling order in a local `Hierarchy`. Local node zero
anchors the list of children and is excluded from the scheduling graph.
This keeps the input and output nodes first even after reusing local slots.
A separate graph holds the module root and nodes detached during a rewrite.
Metadata is indexed by global handle.

### Edges and reparenting

Edges between siblings live in their region's portgraph. Each region also
indexes its end of every inter-region edge by global node and port offset.
`linked_ports` yields the local links followed by the external ones. A single
output may have users both in its own region and inside a nested region.
Counting edges currently walks the region table and counts the external
outputs as well as each portgraph's links.

Use [`set_parent`](hugr-core/src/hugr/internal.rs) as the first test of the
mapping. Suppose `a` and `b` are siblings and `c` is in another region, with
edges `a -> b` and `b -> c`. When moving `b` into `c`'s region, we need to
do three things.

- Keep all three public handles and both pairs of ports.
- Move `b`'s operation, update both tables and append `b` to its new siblings.
- Move `a -> b` to the inter-region edge table and `b -> c` to the new
  region's portgraph.

Check the result through the same view methods on both implementations.
A rewrite can temporarily leave an invalid HUGR. Check validity once the
rewrite is complete.

### Scheduling

[`SchedulingGraph`](hugr-core/src/hugr/views.rs) borrows the region's graph and
sibling list. For a value captured by a nested region, the scheduler adds an
ordering edge from the producer to the enclosing operation. Both endpoints
must be translated to local indices. In `Hugr` we find these dependencies by
checking every child's value outputs. Nugr can restrict the search to the
producers in the region's inter-region edge index. For a region with only
local edges this skips the search altogether.

[Validation](hugr-core/src/hugr/validate.rs) keeps a node map alongside each
dominator tree. We share both tables using `Arc`, so a schedule owns a snapshot
without copying the tables. Changing a node's location while a snapshot is
live copies the global table and any shared reverse tables being modified.
The existing `RegionPortgraphNodes` associated type can express this directly.

The DAG check counts every node visited by the topological traversal.
A scheduling graph only contains the children. Filtering out the parent's
index could exclude a child that happens to have the same local index.

## Benchmarks

The [benchmark](benches/nugr/src/main.rs) is a separate Cargo workspace so
we can use downstream tket passes against the local HUGR crates. It builds
a fresh input for each sample. Both backends run the same generic Rust code.

- **Flat** and **many** perform 1,024 borrow/return pairs on an array of
  qubits, in one function or split evenly across 128 functions.
  `BorrowSquashPass` removes 1,023 and 896 redundant pairs respectively.
- **Adder** calls the Guppy Algorithms full adder in a loop. **Ripple** adds
  two 16-qubit registers with the ripple-carry adder. Both use Guppy's minimal
  optimisations, then tket's `QSystemRebasePass` for Helios and `QSystemLLVMPass`.

| Input | Nodes before → after | Non-empty regions | Children per region (min / median / max) | Inter-region edges / total |
| --- | ---: | ---: | ---: | ---: |
| Flat | 4,100 → 2,054 | 2 | 1 / 4,098 / 4,098 | 0 / 6,145 |
| Many | 4,481 → 2,689 | 129 | 34 / 34 / 128 | 0 / 6,272 |
| Adder | 179 → 254 | 38 | 2 / 4 / 11 | 5 / 220 |
| Ripple | 1,783 → 1,792 | 256 | 2 / 3 / 97 | 53 / 2,319 |

Region and edge counts describe the input, including the module. The median
is the middle element of the sorted sizes, taking the upper one for even counts.

`check` validates both graphs before and after rewriting, compares traversal
counts and graph sizes, and verifies both LLVM modules. The array examples
give identical LLVM IR. For both Guppy examples the allocator assigns different
node indices to newly inserted operations. These appear in local names and
private function names. The IR matches byte for byte after LLVM's `strip` pass.

### Reproducing the comparison

Use LLVM 21 and a Python environment with Guppy Algorithms installed.
The runs below used Guppy Algorithms at `546f9a1c`, guppylang 1.0.1 and
hugr-py 0.18.3. From the repository root, generate both input envelopes
and run the checks before measuring each backend.

```sh
python benches/nugr/adder.py /tmp
cd benches/nugr
cargo build --release --locked
for input in flat many /tmp/nugr-adder.hugr /tmp/nugr-ripple.hugr
do
    for mode in '' canonical
    do
        for backend in check hugr nugr
        do
            echo "$input $mode $backend"
            target/release/nugr-bench "$backend" "$input" $mode || exit 1
        done
    done
done
```

For memory measurements, build with
`cargo build --release --locked --features peak_alloc` and repeat the loop.
Only use the last two columns from this build. The allocator tracks peak
live bytes requested through Rust's global allocator, including the graph
and process-wide registries. It resets the peak before each stage, after
the source graph has been consumed. LLVM's native allocations are excluded.

### Results

Each process reports the median of 21 samples after one warm-up. Run a
separate process per input, layout and backend. The runs used an Apple M3, LLVM
21.1.8 and Rust 1.101.0-beta.1. Traversal includes finding dataflow parents,
building their scheduling graphs, topologically sorting the children and
looking up each operation tag. LLVM emission includes setting up the codegen
extensions and emitting the module. Input generation, loading and verification
are outside the timings.

For the original inputs we ran each pair five times, alternating which
backend ran first. The table gives the median of those five medians in µs.
The last two columns give the peak Rust heap in KiB from a separate
instrumented run. The two traversals measure the same operation before and
after the pass. Neither is part of the pass or LLVM time.

| Input | Backend | Convert | Traverse | Pass | Traverse after | LLVM | Pass KiB | LLVM KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Flat | Hugr | — | 945.8 | 1,048.6 | 299.0 | 1,251.2 | 4,832 | 2,130 |
| Flat | Nugr | 379.1 | 913.5 | 1,294.3 | 290.7 | 1,312.3 | 4,330 | 1,640 |
| Many | Hugr | — | 1,013.3 | 953.6 | 470.7 | 2,670.4 | 4,839 | 2,398 |
| Many | Nugr | 530.8 | 975.5 | 1,217.2 | 445.6 | 2,837.9 | 4,476 | 2,044 |
| Adder | Hugr | — | 45.7 | 2,892.1 | 64.8 | 822.8 | 1,573 | 1,274 |
| Adder | Nugr | 28.8 | 39.1 | 2,843.0 | 60.3 | 801.9 | 1,581 | 1,303 |
| Ripple | Hugr | — | 456.8 | 13,908.4 | 472.9 | 6,670.5 | 7,073 | 4,470 |
| Ripple | Nugr | 250.3 | 391.1 | 13,717.0 | 436.2 | 6,321.9 | 6,965 | 4,569 |

Both Guppy programs traversed faster in every pair, including after the
passes. The pass and LLVM timings went in both directions. For example,
LLVM emission on Ripple ranged from 6.5% faster to 3.1% slower. Converting
Ripple costs about as much as four of the pre-pass traversal savings.
Peak Rust allocations on the Guppy inputs stayed within 3% of Hugr.

On Flat and Many, the rewrite took longer in every pair. Peak Rust heap
fell by 10% and 8% during the pass, and by 23% and 15% during emission.
The measurement excludes any peak while converting the graph.

The traversal improvement depends on how we find non-local dependencies.
An earlier Nugr implementation checked every child, as Hugr does. In one
run it took 48.7 µs on Adder and 480.8 µs on Ripple before the passes,
both slower than Hugr. Indexing inter-region links by region lets us skip
most of that work. We can't attribute the saving to locality alone.

### What if we compact the input first?

With `canonical`, both backends start with the same call to
[`Hugr::canonicalize_nodes`](hugr-core/src/hugr.rs) before conversion.
This puts siblings together in the global tables. It can also move or
duplicate constants. The Guppy examples exposed a bug here where sorting
conditional cases changed which case a tag selected. We now preserve case
order and test it with cases taking different inputs.

Each cell gives Hugr / Nugr times in µs for one pair of runs. The first
column measures the same preparation step in both processes.

| Input | Canonicalise | Convert | Traverse | Pass | Traverse after | LLVM |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Flat | 210,820 / 218,552 | — / 374 | 931 / 875 | 1,021 / 1,264 | 290 / 282 | 1,229 / 1,303 |
| Many | 31,846 / 32,412 | — / 470 | 1,016 / 934 | 945 / 1,097 | 477 / 443 | 2,627 / 2,630 |
| Adder | 180 / 182 | — / 28 | 44.8 / 38.7 | 2,756 / 2,810 | 63.5 / 60.5 | 797 / 798 |
| Ripple | 6,845 / 6,964 | — / 241 | 450 / 388 | 13,098 / 13,552 | 466 / 426 | 6,203 / 6,272 |

The traversal saving on the Guppy examples persists after compaction.
Compare the backends within each row. The two layouts produced different
edge counts after rewriting Adder (379 original, 378 compacted) and Ripple
(2,892 original, 2,871 compacted). The backends agreed for each layout.

### Profiling tket's Normalize pipeline

How much time does each pass add when we switch from Hugr to Nugr?
The [profiler](benches/nugr/src/bin/normalize.rs) follows the nine stages
of `Normalize::default()` in tket 0.23.2. Both experiments use the same
mutation API here. The local LLVM dispatch option has no effect on these
passes.

Use the Guppy Algorithms environment described above. From the repository
root, run

```sh
cargo build --release --locked --manifest-path benches/nugr/Cargo.toml --bin normalize
python benches/nugr/normalize.py /tmp/nugr-profile
```

The [driver](benches/nugr/normalize.py) generates the two adders, a 16-qubit
QFT, a unary iteration QROM with 32 eight-bit words and a uniform state
preparation over 27 states. It saves the inputs and raw timings in ns.
Each run has one warm-up and 40 measured pairs, alternating which backend
runs first. Repeat in reverse program order for 80 pairs per input.

Each pipeline starts with a fresh graph. Time the passes consecutively,
excluding loading, conversion and validation. Validate every output and
compare its edge count and multiset of operation names with stock Normalize
on Hugr. All checks passed. These checks don't establish semantic equivalence.

The table gives median paired differences (Nugr − Hugr) in µs. Negative
values favour Nugr. The total is the median of the differences for whole
pipelines, so the rows needn't sum to it.

| Pass | Adder | QFT | Ripple | QROM | State prep |
| --- | ---: | ---: | ---: | ---: | ---: |
| NormalizeCFG | 73.5 | 187.7 | 583.7 | 1,582.3 | 1,556.5 |
| ModifierResolver | 7.3 | 25.0 | 94.3 | 157.3 | 257.1 |
| InlineFunctions | 13.7 | 54.0 | 118.5 | 602.8 | 403.8 |
| RemoveDeadFuncs | 8.2 | 23.5 | 28.7 | 130.6 | 110.2 |
| InlineDFGs | 26.1 | 73.1 | 195.9 | 633.8 | 870.4 |
| Untuple | 12.4 | 45.5 | 123.1 | 123.1 | 316.6 |
| ConstantFold | 20.4 | 94.9 | 365.3 | 2,439.6 | 1,558.0 |
| BorrowSquash | 2.7 | 13.8 | 44.5 | 170.9 | 126.2 |
| RedundantOrderEdges | −2.0 | −15.3 | −34.0 | −274.6 | −102.9 |
| Total (µs) | 165.3 | 513.3 | 1,533.1 | 5,709.7 | 5,191.9 |
| Median slowdown | 13.9% | 9.4% | 11.7% | 10.0% | 12.9% |

CFG normalisation and DFG inlining together accounted for 39–60% of the
extra time. Including constant folding brings that to 71–81%. For each
group, sum its differences within each pair and divide their median by
the median total difference.

Start by profiling [reparenting](hugr-core/src/hugr/nugr/mutate.rs).
Both CFG normalisation and [DFG inlining](hugr-core/src/hugr/patch/inline_dfg.rs)
move children one at a time. A link between two moving siblings can become
external on the first move and local again on the second. Measure how often
that happens before introducing a bulk move. These timings only isolate
the passes. They don't tell us how much time the link updates take.

Constant folding merits separate investigation on QROM. It takes roughly
41 ms on Hugr, so even a 6% slowdown costs more than any other pass there.

### Moving siblings together

[`HugrMutInternals::move_children(source, target, skip)`](hugr-core/src/hugr/internal.rs)
appends a group of siblings in order. [Inlining](hugr-core/src/hugr/patch/inline_dfg.rs)
leaves the first two children behind for rewiring. A
[replacement](hugr-core/src/hugr/patch/replace.rs) adopting an old node's
children moves all of them. Other backends can use the default loop over
`set_parent`.

[Nugr](hugr-core/src/hugr/nugr/mutate.rs) can transfer a whole region into
an empty parent by moving the box and updating each child's parent in the
global table. The local indices and links stay in place. For a partial
move or a non-empty destination, save each incident link as its first
endpoint moves. Reconnect the links once all the children are in place.
This avoids creating a temporary external link between two moving siblings.
It still costs space for the saved links.

There are three more loops over `set_parent` in tket's `NormalizeCFGPass`.
The [driver](benches/nugr/bulk.py) can replace them with `move_children` in
a copy of tket 0.23.2 under the benchmark's target directory. The original
checkout, registry sources and benchmark lockfile stay unchanged.

Use the inputs generated by `normalize.py` above. Run the two variants
from the repository root, keeping the CSV files in separate directories.

```sh
cargo build --release --locked --manifest-path benches/nugr/Cargo.toml --bin normalize
mkdir -p /tmp/nugr-stock /tmp/nugr-bulk
cp /tmp/nugr-profile/*.hugr /tmp/nugr-stock/
cp /tmp/nugr-profile/*.hugr /tmp/nugr-bulk/
python3 benches/nugr/bulk.py /tmp/nugr-stock --stock-tket
python3 benches/nugr/bulk.py /tmp/nugr-bulk
```

Each sample runs Hugr and both Nugr strategies on fresh copies of the same
input. Cycle through all six execution orders, with 36 samples per program
and a second run in reverse program order. Compare times within each of the
72 triples. During a separate warm-up, count links between distinct moving
siblings once per move, including parallel links. A link can move more than
once over the pipeline.

#### Bulk move results

Each percentage is a median paired change in elapsed time. The first two
columns compare bulk moves with single moves on Nugr. The last two compare
Nugr with Hugr using the same version of tket in each pair. Both runs
validated every output and checked operation names and edge counts against
the corresponding `Normalize::default()` on Hugr.

| Input | Bulk vs single, stock | Bulk vs single, patched | Bulk vs Hugr, stock | Bulk vs Hugr, patched |
| --- | ---: | ---: | ---: | ---: |
| Adder | −3.1% | −4.9% | +5.1% | +2.6% |
| QFT | −1.5% | −1.8% | +6.4% | +5.9% |
| Ripple | −2.7% | −3.4% | +9.2% | +7.7% |
| QROM | −1.1% | −1.9% | +8.6% | +7.2% |
| State prep | −2.4% | −3.2% | +10.2% | +9.7% |

With the three tket loops patched, the two passes that move siblings
benefited on every input. The counts below cover the entire pipeline.
Whole transfers are a subset of the non-empty batches. Internal links
would each have crossed a region boundary temporarily with single moves.

| Input | Batches | Whole transfers | Nodes moved | Internal links | NormalizeCFG vs single | InlineDFGs vs single |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Adder | 24 | 6 | 152 | 148 | −37.0% | −21.6% |
| QFT | 81 | 21 | 376 | 350 | −25.3% | −18.9% |
| Ripple | 190 | 51 | 1,129 | 1,192 | −32.1% | −18.1% |
| QROM | 804 | 227 | 3,325 | 3,234 | −24.3% | −15.4% |
| State prep | 540 | 135 | 3,799 | 3,883 | −30.1% | −27.7% |

Keep bulk moves enabled on Nugr. The full pipeline improved in both run
orders for every input, even with stock tket. Hugr remained faster throughout.
On QROM, constant folding alone still took about 42 ms of the 60 ms total
on Nugr. Its paired change from batching was −0.4%. Profile that pass
separately before adding more special cases to the move implementation.

## Second experiment – work directly on a region

The [LLVM dataflow traversal](hugr-llvm/src/emit/ops.rs) visits nodes in a
region's topological order. Looking up the operation via
`h.get_optype(sg.pg_to_node(n))` converts the local index to a global handle,
looks up the containing region and recovers the same local index.

[`SchedulingGraph::local_optype`](hugr-core/src/hugr/views.rs) borrows the
operation directly from the region's table. Use it with indices from that
schedule only. Slot zero anchors the hierarchy and doesn't occur in the
traversal. The table can have holes, so iterating the slice directly would
also visit unused slots. Backends without the table return `None`.

```rust
let sg = h.scheduling_graph(parent);
for n in Topo::new(sg.petgraph()).iter(sg.petgraph()) {
    let op = sg.local_optype(n).unwrap_or_else(|| h.get_optype(sg.pg_to_node(n)));
    // Inspect op here. Use sg.pg_to_node(n) to retain a handle beyond this walk.
}
```

[`EmitHugr::with_local_ops(true)`](hugr-llvm/src/emit.rs) opts into this
lookup for dataflow dispatch. The emitter still needs a global node for
wire mailboxes and extension handlers. It reuses the borrowed operation to
choose the handler. The default path and backends without a local table
continue to use global handles. The tket passes are unchanged.

### Reproducing the paired measurements

Generate the inputs as above. From the repository root, run

```sh
cargo build --manifest-path benches/nugr/Cargo.toml --release --locked
python3 benches/nugr/regions.py /tmp
```

The [driver](benches/nugr/regions.py) runs the checks first. Both emission
paths on the same Nugr must produce byte-identical LLVM IR before stripping
any names. Each sample uses a fresh Nugr and runs both paths on it,
alternating which goes first. The two emitters use separate LLVM contexts.

- **Lookup** replays the input's topological order 32 times and reports the
  average per walk. This isolates the cost of reading the operation tags
  with the schedule and local indices already available.
- **Before** and **after** include finding the dataflow regions, constructing
  the schedules, sorting and reading the tags on either side of the rewrite.
- **LLVM** measures emission after the rewrite. Each pair shares one rewrite.
  Conversion, rewriting and the independent traversals are outside this time.

The `regions` command prints raw samples in nanoseconds. After one warm-up
the driver takes 40 pairs per input and layout. It reports the median of
`local / global - 1` across pairs, and separately for each execution order.

### Paired results

All eight comparisons passed validation. The two Nugr paths emitted
byte-identical LLVM IR in each case, including the Guppy programs.

The table gives the median paired change in elapsed time. Negative values
mean local access took less time. The final column splits LLVM measurements
by which path ran first (global first / local first).

| Input | Layout | Lookup | Before | After | LLVM | LLVM by order |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Flat | Original | −73.5% | −0.8% | −2.3% | −1.3% | −4.4% / +2.5% |
| Many | Original | −76.6% | −1.4% | −1.8% | −0.9% | −2.5% / +1.3% |
| Adder | Original | −76.9% | −0.6% | −2.4% | −1.0% | −2.9% / +2.2% |
| Ripple | Original | −78.3% | −1.2% | −1.2% | 0.0% | −2.5% / +1.6% |
| Flat | Canonical | −72.3% | −1.3% | −2.1% | −1.5% | −5.5% / +5.9% |
| Many | Canonical | −75.2% | −1.0% | −1.0% | −0.9% | −2.7% / +2.6% |
| Adder | Canonical | −76.8% | −0.9% | −1.5% | +0.1% | −2.7% / +2.1% |
| Ripple | Canonical | −77.4% | −1.0% | −0.6% | +0.1% | −2.2% / +1.6% |

For example, reading all the tags in Ripple's original input took 6.57 µs
via global handles and 1.44 µs via local indices. The whole traversal via
global handles took 390 µs. Even eliminating those lookups entirely would
save little on this workload.

The second emission was faster in every input and layout when grouped by
order. We can't distinguish a reliable LLVM saving from that effect.
Keep the global `Node` interface. Before extending the region API, profile
schedule construction and topological sorting separately. The earlier
`BorrowSquashPass` slowdown is still open. This experiment only changes
read access during traversal and dispatch.
