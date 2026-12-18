"""HUGR prelude values."""

from __future__ import annotations

from dataclasses import dataclass

from hugr import ext, model, tys, val
from hugr._serialization import tys as stys
from hugr.std._util import _load_extension

PRELUDE_EXTENSION = _load_extension("prelude")

STRING_T_DEF = PRELUDE_EXTENSION.types["string"]

STRING_T = STRING_T_DEF.instantiate([])


@dataclass
class StringVal(val.ExtensionValue):
    """Custom value for a string."""

    v: str

    def to_value(self) -> val.Extension:
        name = "ConstString"
        return val.Extension(
            name,
            typ=STRING_T,
            val=self.v,
        )

    def __str__(self) -> str:
        return f"{self.v}"

    def _resolve_used_extensions_inplace(
        self,
        resolver: ext.UsedExtensionResolver,
        registry: ext.ExtensionRegistry | None = None,
    ) -> None:
        resolver.register(PRELUDE_EXTENSION)

@dataclass(frozen=True)
class USize(tys.Type):
    """The Prelude unsigned size type."""

    def _to_serial(self) -> stys.USize:
        return stys.USize()

    def type_bound(self) -> tys.TypeBound:
        return tys.TypeBound.Copyable

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render this unsigned-size type."""
        return repr(self)

    def __repr__(self) -> str:
        return "USize"

    def to_model(self) -> model.Term:
        return model.Apply("prelude.usize")

    def _resolve_used_extensions(
        self,
        resolver: ext.UsedExtensionResolver,
        registry: ext.ExtensionRegistry | None = None,
    ) -> tys.Type:
        from hugr.std.prelude import PRELUDE_EXTENSION

        resolver.register(PRELUDE_EXTENSION)

        return self
