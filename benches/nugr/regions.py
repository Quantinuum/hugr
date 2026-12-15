"""Compare paired global and region-local timings from nugr-bench."""

import csv
import subprocess
import sys
from pathlib import Path
from statistics import median


def compare(binary: Path, source: str, canonical: bool) -> None:
    """Check the IR, then report time per walk and the paired change by order."""
    args = [source, "canonical"] if canonical else [source]
    print(source, "canonical" if canonical else "original", flush=True)
    subprocess.run([binary, "check", *args], check=True)
    output = subprocess.check_output([binary, "regions", *args], text=True)
    rows = list(csv.DictReader(output.splitlines()))
    print("stage     global µs   local µs   paired   global first   local first")
    for stage in ("lookup", "before", "after", "llvm"):
        base = [int(row[f"{stage}_global"]) for row in rows]
        local = [int(row[f"{stage}_local"]) for row in rows]
        changes = [b / a - 1 for a, b in zip(base, local, strict=True)]
        print(
            f"{stage:8} {median(base) / 1000:10.3f} {median(local) / 1000:10.3f}"
            f" {median(changes):+8.1%} {median(changes[::2]):+14.1%}"
            f" {median(changes[1::2]):+13.1%}",
            flush=True,
        )


if __name__ == "__main__":
    bench = Path(__file__).resolve().parent / "target/release/nugr-bench"
    directory = Path(sys.argv[1])
    for mode in (False, True):
        for name in ("flat", "many", "nugr-adder.hugr", "nugr-ripple.hugr"):
            path = str(directory / name) if name.endswith(".hugr") else name
            compare(bench, path, mode)
