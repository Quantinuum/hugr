"""HUGR pointer operations."""

from __future__ import annotations

from dataclasses import dataclass

from hugr import tys
from hugr.std._util import _load_extension

EXTENSION = _load_extension("ptr")

PTR_T_DEF = EXTENSION.types["ptr"]


@dataclass(frozen=True, eq=False)
class Ptr(tys.ExtType):
    """Pointer type with a fixed element type."""

    def __init__(self, ty: tys.Type) -> None:
        ty_arg = tys.TypeTypeArg(ty)

        super().__init__(PTR_T_DEF, (ty_arg,))

    @property
    def ty(self) -> tys.Type:
        """Returns the type of the pointer."""
        assert isinstance(
            self.args[0], tys.TypeTypeArg
        ), "Pointer elements must have a valid type"
        return self.args[0].ty
