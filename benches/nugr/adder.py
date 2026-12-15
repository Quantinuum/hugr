"""Generate the Guppy Algorithms inputs for the Nugr benchmark."""

import sys
from pathlib import Path

from guppyalgos.arithmetic.addition.bit_adders import full_adder
from guppyalgos.arithmetic.addition.ripple_carry_addition import ripple_carry_adder
from guppylang import guppy
from guppylang.std.builtins import array
from guppylang.std.quantum import discard, discard_array, qubit


@guppy
def adder() -> None:
    """Apply a full adder repeatedly to the same register."""
    a, b, c, d = qubit(), qubit(), qubit(), qubit()
    for _ in range(32):
        full_adder(a, b, c, d)
    discard(a)
    discard(b)
    discard(c)
    discard(d)


@guppy
def ripple() -> None:
    """Add two 16-qubit registers."""
    a = array(qubit() for _ in range(16))
    b = array(qubit() for _ in range(16))
    c = qubit()
    ripple_carry_adder(a, b, c)
    discard_array(a)
    discard_array(b)
    discard(c)


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    for name, program in [("adder", adder), ("ripple", ripple)]:
        package = program.with_minimal_opt().compile()
        (directory / f"nugr-{name}.hugr").write_bytes(package.to_bytes())
