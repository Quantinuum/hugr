"""Generate the additional Guppy inputs and profile tket's Normalize passes."""

import csv
import subprocess
import sys
from pathlib import Path
from statistics import median

from guppyalgos.arithmetic.comparator import comparator_ripple_subtractor
from guppyalgos.gate_decompositions.cnx import cnx
from guppyalgos.qft.qft import qft
from guppyalgos.qrom import qrom_unary_iteration
from guppyalgos.state_preparation import uniform_state
from guppyalgos.utils import qarray
from guppylang import guppy
from guppylang.std.quantum import discard_array, h

from adder import adder, ripple

prep = uniform_state(27, cnx, comparator_ripple_subtractor)
lookup = qrom_unary_iteration(
    [[bool((i * 157 + 13) & (1 << k)) for k in range(8)] for i in range(32)]
)


@guppy
def fourier() -> None:
    """Apply a 16-qubit QFT."""
    reg = qarray(16)
    qft(reg)
    discard_array(reg)


@guppy
def state() -> None:
    """Prepare a uniform superposition over 27 states."""
    reg = qarray(5)
    prep(reg)
    discard_array(reg)


@guppy
def rom() -> None:
    """Query a 32-word QROM in superposition."""
    idx = qarray(5)
    reg = qarray(8)
    for i in range(5):
        h(idx[i])
    lookup(idx, reg)
    discard_array(idx)
    discard_array(reg)


def report(path: Path, repeat: Path) -> None:
    """Summarise paired times in microseconds, separating the two run orders."""
    with path.open() as f:
        rows = list(csv.DictReader(f))
    with repeat.open() as f:
        rows.extend(csv.DictReader(f))
    assert len(rows) == 160
    stages = list(rows[0])[2:]

    def extra_time(row_a, row_b, names):
        """Return the combined change for one pair before taking medians."""
        return sum(int(row_b[s]) - int(row_a[s]) for s in names)

    print(path.stem)
    pairs = list(zip(rows[::2], rows[1::2], strict=True))
    total = median(extra_time(a, b, stages) for a, b in pairs)
    for group in [("cfg", "dfgs"), ("cfg", "dfgs", "fold")]:
        delta_ns = median(extra_time(a, b, group) for a, b in pairs)
        print("+".join(group), f"{delta_ns / total:.0%} of extra time" if total else "no change")
    print("stage          Hugr     Nugr    delta    Hugr first    Nugr first")
    for stage in [*stages, "total"]:
        times = [
            (sum(int(r[s]) for s in stages) if stage == "total" else int(r[stage]))
            / 1000
            for r in rows
        ]
        a, b = times[::2], times[1::2]
        delta = [y - x for x, y in zip(a, b, strict=True)]
        if stage == "total":
            print(f"Paired slowdown {median(d / x for d, x in zip(delta, a, strict=True)):+.1%}")
        print(
            f"{stage:10} {median(a):8.1f} {median(b):8.1f} {median(delta):+8.1f}"
            f" {median(delta[::2]):+12.1f} {median(delta[1::2]):+12.1f}"
        )


if __name__ == "__main__":
    binary = Path(__file__).resolve().parent / "target/release/normalize"
    directory = Path(sys.argv[1])
    directory.mkdir(exist_ok=True, parents=True)
    programs = [
        ("adder", adder),
        ("ripple", ripple),
        ("fourier", fourier),
        ("rom", rom),
        ("state", state),
    ]
    for name, program in programs:
        source = directory / f"{name}.hugr"
        source.write_bytes(program.with_minimal_opt().compile().to_bytes())
    for suffix, order in [(".csv", programs), (".repeat.csv", reversed(programs))]:
        for name, _ in order:
            source = directory / f"{name}.hugr"
            with source.with_suffix(suffix).open("w") as stream:
                subprocess.run([binary, source], stdout=stream, check=True)
    for name, _ in programs:
        report(directory / f"{name}.csv", directory / f"{name}.repeat.csv")
