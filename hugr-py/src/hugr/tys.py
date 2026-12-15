"""HUGR edge kinds, types, type parameters and type arguments.

Built-in types store their sequences as tuples. Constructors accept sequences
and snapshot mutable inputs. Extension type definitions remain registry-owned.
"""

from __future__ import annotations

import base64
from collections.abc import Sequence
from copy import copy
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Literal, Protocol, cast, runtime_checkable

from typing_extensions import Self, deprecated

import hugr._serialization.tys as stys
import hugr.model as model
from hugr.utils import (
    comma_sep_repr,
    comma_sep_str,
    comma_sep_str_paren,
    name_w_args,
    name_w_args_render,
    ser_it,
)

if TYPE_CHECKING:
    from collections.abc import Iterable

    from semver import Version

    from hugr import ext
    from hugr.ext import ExtensionRegistry, UsedExtensionResolver

ExtensionId = stys.ExtensionId
ExtensionSet = stys.ExtensionSet
TypeBound = stys.TypeBound
Visibility = Literal["Public", "Private"]


@runtime_checkable
class TypeParam(Protocol):
    """A HUGR type parameter."""

    def _to_serial(self) -> stys.BaseTypeParam:
        """Convert to serializable model."""
        ...  # pragma: no cover

    def _to_serial_root(self) -> stys.TypeParam:
        return stys.TypeParam(root=self._to_serial())  # type: ignore[arg-type]

    def to_model(self) -> model.Term:
        """Convert the type parameter to a model Term."""
        raise NotImplementedError(self)

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> TypeParam:
        """Resolve the extensions required to define this type parameter.

        Args:
            resolver: The resolver to track used and unresolved extensions.
            registry: A registry to resolve unresolved extensions from.
                If None, opaque types will not be resolved.

        Returns:
            The resolved type parameter.
        """
        return self


@runtime_checkable
class TypeArg(Protocol):
    """A HUGR type argument, which can be bound to a :class:TypeParam."""

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render the argument with the requested nested type options."""
        return str(self)

    def _to_serial(self) -> stys.BaseTypeArg:
        """Convert to serializable model."""
        ...  # pragma: no cover

    def _to_serial_root(self) -> stys.TypeArg:
        return stys.TypeArg(root=self._to_serial())  # type: ignore[arg-type]

    @deprecated("Call `used_extensions` on the hugr instead.")
    def resolve(self, registry: ext.ExtensionRegistry) -> TypeArg:
        """Resolve types in the argument using the given registry."""
        from hugr.ext import UsedExtensionResolver

        return self._resolve_used_extensions(UsedExtensionResolver(), registry)

    def to_model(self) -> model.Term | model.Splice:
        """Convert the type argument to a model Term."""
        raise NotImplementedError(self)

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> TypeArg:
        """Resolve the extensions required to define this type argument.

        Args:
            resolver: The resolver to track used and unresolved extensions.
            registry: A registry to resolve unresolved extensions from.
                If None, opaque types will not be resolved.

        Returns:
            The resolved type argument.
        """
        return self


@runtime_checkable
class Type(Protocol):
    """A HUGR type."""

    def type_bound(self) -> stys.TypeBound:
        """The bound of this type.

        Example:
            >>> Tuple(Bool, Bool).type_bound()
            TypeBound.Copyable
            >>> Tuple(Qubit, Bool).type_bound()
            TypeBound.Linear
        """
        ...  # pragma: no cover

    def _to_serial(self) -> stys.BaseType:
        """Convert to serializable model."""
        ...  # pragma: no cover

    def _to_serial_root(self) -> stys.Type:
        return stys.Type(root=self._to_serial())  # type: ignore[arg-type]

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render the type with optional versions and qualified extension names."""
        ...  # pragma: no cover

    def type_arg(self) -> TypeTypeArg:
        """The :class:`TypeTypeArg` for this type.

        Example:
            >>> Qubit.type_arg()
            TypeTypeArg(ty=Qubit)
        """
        return TypeTypeArg(self)

    @deprecated("Call `used_extensions` on the hugr instead.")
    def resolve(self, registry: ext.ExtensionRegistry) -> Type:
        """Resolve types in the type using the given registry."""
        from hugr.ext import UsedExtensionResolver

        return self._resolve_used_extensions(UsedExtensionResolver(), registry)

    def to_model(self) -> model.Term | model.Splice:
        """Convert the type to a model Term."""
        raise NotImplementedError(self)

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> Type:
        """Resolve the extensions required to define this type.

        Does not include transitive dependencies required by the returned
        extension definitions, to avoid infinite recursion.

        Args:
            resolver: The resolver to track used and unresolved extensions.
            registry: A registry to resolve unresolved extensions from.
                If None, opaque types will not be resolved.

        Returns:
            The resolved type.
        """
        return self


#: Read-only sequence of types. Built-in signatures and operations store tuples.
TypeRow = Sequence[Type]


def _resolve_typerow_exts(
    row: TypeRow,
    resolver: UsedExtensionResolver,
    registry: ExtensionRegistry | None = None,
) -> tuple[Type, ...]:
    """Resolve the extensions required to define a row of types.

    Returns the resolved row without modifying the original.

    Args:
        row: The row of types.
        resolver: The resolver to track used and unresolved extensions.
        registry: A registry to resolve unresolved extensions from.
            If None, opaque types will not be resolved.

    Example:
        >>> from hugr.ext import UsedExtensionResolver
        >>> _resolver = UsedExtensionResolver()
        >>> _ = _resolve_typerow_exts((Qubit, USize()), _resolver)
        >>> _resolver.result().ids()
        {'prelude'}
    """
    resolved = tuple(ty._resolve_used_extensions(resolver, registry) for ty in row)
    if type(row) is tuple and all(
        new is old for new, old in zip(resolved, row, strict=True)
    ):
        return row
    return resolved


# --------------------------------------------
# --------------- TypeParam ------------------
# --------------------------------------------


@dataclass(frozen=True)
class TypeTypeParam(TypeParam):
    """A type parameter indicating a type with a given boumd."""

    bound: TypeBound

    def _to_serial(self) -> stys.TypeTypeParam:
        return stys.TypeTypeParam(b=self.bound)

    def __str__(self) -> str:
        return str(self.bound)

    def to_model(self) -> model.Term:
        # Note that we drop the bound.
        return model.Apply("core.type")


@dataclass(frozen=True)
class BoundedNatParam(TypeParam):
    """A type parameter indicating a natural number with an optional upper bound."""

    upper_bound: int | None = None

    def _to_serial(self) -> stys.BoundedNatParam:
        return stys.BoundedNatParam(bound=self.upper_bound)

    def __str__(self) -> str:
        if self.upper_bound is None:
            return "Nat"
        return f"Nat({self.upper_bound})"

    def to_model(self) -> model.Term:
        # Note that we drop the bound.
        return model.Apply("core.nat")


@dataclass(frozen=True)
class StringParam(TypeParam):
    """String type parameter."""

    def _to_serial(self) -> stys.StringParam:
        return stys.StringParam()

    def __str__(self) -> str:
        return "String"

    def to_model(self) -> model.Term:
        return model.Apply("core.str")


@dataclass(frozen=True)
class FloatParam(TypeParam):
    """Float type parameter."""

    def _to_serial(self) -> stys.FloatParam:
        return stys.FloatParam()

    def __str__(self) -> str:
        return "Float"

    def to_model(self) -> model.Term:
        return model.Apply("core.float")


@dataclass(frozen=True)
class BytesParam(TypeParam):
    """Bytes type parameter."""

    def _to_serial(self) -> stys.BytesParam:
        return stys.BytesParam()

    def __str__(self) -> str:
        return "Bytes"

    def to_model(self) -> model.Term:
        return model.Apply("core.bytes")


@dataclass(frozen=True)
class ListParam(TypeParam):
    """Type parameter which requires a list of type arguments."""

    param: TypeParam

    def _to_serial(self) -> stys.ListParam:
        return stys.ListParam(param=self.param._to_serial_root())

    def __str__(self) -> str:
        return f"[{self.param}]"

    def to_model(self) -> model.Term:
        item_type = self.param.to_model()
        return model.Apply("core.list", (item_type,))

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> TypeParam:
        return ListParam(self.param._resolve_used_extensions(resolver, registry))


@dataclass(frozen=True)
class TupleParam(TypeParam):
    """Type parameter which requires a tuple of type arguments."""

    params: Sequence[TypeParam]

    def __post_init__(self) -> None:
        if type(self.params) is not tuple:
            object.__setattr__(self, "params", tuple(self.params))

    def _to_serial(self) -> stys.TupleParam:
        return stys.TupleParam(params=ser_it(self.params))

    def __str__(self) -> str:
        return f"({comma_sep_str(self.params)})"

    def to_model(self) -> model.Term:
        item_types = model.List([param.to_model() for param in self.params])
        return model.Apply("core.tuple", (item_types,))

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> TypeParam:
        return TupleParam(
            [
                param._resolve_used_extensions(resolver, registry)
                for param in self.params
            ]
        )


@dataclass(frozen=True)
class ConstParam(TypeParam):
    """Type parameter which requires a constant value."""

    ty: Type

    def _to_serial(self) -> stys.ConstParam:
        return stys.ConstParam(ty=self.ty._to_serial_root())

    def __str__(self) -> str:
        return f"Const({self.ty!s})"

    def to_model(self) -> model.Term:
        ty = cast(model.Term, self.ty.to_model())
        return model.Apply("core.const", (ty,))

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> TypeParam:
        return ConstParam(self.ty._resolve_used_extensions(resolver, registry))


# ------------------------------------------
# --------------- TypeArg ------------------
# ------------------------------------------


@dataclass(frozen=True)
class TypeTypeArg(TypeArg):
    """A type argument for a :class:`TypeTypeParam`."""

    ty: Type

    def _to_serial(self) -> stys.TypeTypeArg:
        return stys.TypeTypeArg(ty=self.ty._to_serial_root())

    def __str__(self) -> str:
        return f"Type({self.ty!s})"

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render the nested type argument."""
        rendered = self.ty.render(
            extension_version=extension_version,
            qualified_name=qualified_name,
        )
        return f"Type({rendered})"

    def to_model(self) -> model.Term | model.Splice:
        return self.ty.to_model()

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> TypeArg:
        resolved_ty = self.ty._resolve_used_extensions(resolver, registry)
        return TypeTypeArg(resolved_ty)


@dataclass(frozen=True)
class BoundedNatArg(TypeArg):
    """A type argument for a :class:`BoundedNatParam`."""

    n: int

    def _to_serial(self) -> stys.BoundedNatArg:
        return stys.BoundedNatArg(n=self.n)

    def __str__(self) -> str:
        return str(self.n)

    def to_model(self) -> model.Term:
        return model.Literal(self.n)


@dataclass(frozen=True)
class StringArg(TypeArg):
    """A utf-8 encoded string type argument."""

    value: str

    def _to_serial(self) -> stys.StringArg:
        return stys.StringArg(arg=self.value)

    def __str__(self) -> str:
        return f'"{self.value}"'

    def to_model(self) -> model.Term:
        return model.Literal(self.value)


@dataclass(frozen=True)
class FloatArg(TypeArg):
    """A floating point type argument."""

    value: float

    def _to_serial(self) -> stys.FloatArg:
        return stys.FloatArg(value=self.value)

    def __str__(self) -> str:
        return f"{self.value}"

    def to_model(self) -> model.Term:
        return model.Literal(self.value)


@dataclass(frozen=True)
class BytesArg(TypeArg):
    """A bytes type argument."""

    value: bytes

    def _to_serial(self) -> stys.BytesArg:
        value = base64.b64encode(self.value).decode()
        return stys.BytesArg(value=value)

    def __str__(self) -> str:
        return "bytes"

    def to_model(self) -> model.Term:
        return model.Literal(self.value)


@dataclass(frozen=True)
class ListArg(TypeArg):
    """Sequence of type arguments for a :class:`ListParam`."""

    elems: Sequence[TypeArg]

    def __post_init__(self) -> None:
        if type(self.elems) is not tuple:
            object.__setattr__(self, "elems", tuple(self.elems))

    def _to_serial(self) -> stys.ListArg:
        return stys.ListArg(elems=ser_it(self.elems))

    def __str__(self) -> str:
        return f"[{comma_sep_str(self.elems)}]"

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render the nested list arguments."""
        elems = ", ".join(
            elem.render(
                extension_version=extension_version,
                qualified_name=qualified_name,
            )
            for elem in self.elems
        )
        return f"[{elems}]"

    def to_model(self) -> model.Term:
        return model.List([elem.to_model() for elem in self.elems])

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> TypeArg:
        return ListArg(
            [elem._resolve_used_extensions(resolver, registry) for elem in self.elems]
        )


@dataclass(frozen=True)
class ListConcatArg(TypeArg):
    """Sequence of lists to concatenate for a :class:`ListParam`."""

    lists: Sequence[TypeArg]

    def __post_init__(self) -> None:
        if type(self.lists) is not tuple:
            object.__setattr__(self, "lists", tuple(self.lists))

    def _to_serial(self) -> stys.ListConcatArg:
        return stys.ListConcatArg(lists=ser_it(self.lists))

    def __str__(self) -> str:
        lists = comma_sep_str(f"... {list}" for list in self.lists)
        return f"[{lists}]"

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render the nested concatenated list arguments."""
        lists = ", ".join(
            "... "
            + item.render(
                extension_version=extension_version,
                qualified_name=qualified_name,
            )
            for item in self.lists
        )
        return f"[{lists}]"

    def to_model(self) -> model.Term:
        return model.List(
            [model.Splice(cast(model.Term, elem.to_model())) for elem in self.lists]
        )

    def flatten(self) -> TypeArg:
        match self.lists:
            case []:
                return ListArg([])
            case [item]:
                return item
            case _:
                return self

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> TypeArg:
        return ListConcatArg(
            [elem._resolve_used_extensions(resolver, registry) for elem in self.lists]
        )


@dataclass(frozen=True)
class TupleArg(TypeArg):
    """Sequence of type arguments for a :class:`TupleParam`."""

    elems: Sequence[TypeArg]

    def __post_init__(self) -> None:
        if type(self.elems) is not tuple:
            object.__setattr__(self, "elems", tuple(self.elems))

    def _to_serial(self) -> stys.TupleArg:
        return stys.TupleArg(elems=ser_it(self.elems))

    def __str__(self) -> str:
        return f"({comma_sep_str(self.elems)})"

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render the nested tuple arguments."""
        elems = ", ".join(
            elem.render(
                extension_version=extension_version,
                qualified_name=qualified_name,
            )
            for elem in self.elems
        )
        return f"({elems})"

    def to_model(self) -> model.Term:
        return model.Tuple([elem.to_model() for elem in self.elems])

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> TypeArg:
        return TupleArg(
            [elem._resolve_used_extensions(resolver, registry) for elem in self.elems]
        )


@dataclass(frozen=True)
class TupleConcatArg(TypeArg):
    """Sequence of tuples to concatenate for a :class:`TupleParam`."""

    tuples: Sequence[TypeArg]

    def __post_init__(self) -> None:
        if type(self.tuples) is not tuple:
            object.__setattr__(self, "tuples", tuple(self.tuples))

    def _to_serial(self) -> stys.TupleConcatArg:
        return stys.TupleConcatArg(tuples=ser_it(self.tuples))

    def __str__(self) -> str:
        tuples = comma_sep_str(f"... {tuple}" for tuple in self.tuples)
        return f"({tuples})"

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render the nested concatenated tuple arguments."""
        tuples = ", ".join(
            "... "
            + item.render(
                extension_version=extension_version,
                qualified_name=qualified_name,
            )
            for item in self.tuples
        )
        return f"({tuples})"

    def to_model(self) -> model.Term:
        return model.Tuple(
            [model.Splice(cast(model.Term, elem.to_model())) for elem in self.tuples]
        )

    def flatten(self) -> TypeArg:
        match self.tuples:
            case []:
                return TupleArg([])
            case [item]:
                return item
            case _:
                return self

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> TypeArg:
        return TupleConcatArg(
            [tup._resolve_used_extensions(resolver, registry) for tup in self.tuples]
        )


@dataclass(frozen=True)
class VariableArg(TypeArg):
    """A type argument variable."""

    idx: int
    param: TypeParam

    def _to_serial(self) -> stys.VariableArg:
        return stys.VariableArg(idx=self.idx, cached_decl=self.param._to_serial_root())

    def __str__(self) -> str:
        return f"${self.idx}"

    def to_model(self) -> model.Term:
        return model.Var(f"_{self.idx}")

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> TypeArg:
        resolved_param = self.param._resolve_used_extensions(resolver, registry)
        return VariableArg(self.idx, resolved_param)


def _render_type_param(
    param: TypeParam, *, extension_version: bool, qualified_name: bool
) -> str:
    """Render a type parameter containing nested types."""
    match param:
        case ConstParam():
            rendered = param.ty.render(
                extension_version=extension_version,
                qualified_name=qualified_name,
            )
            return f"Const({rendered})"
        case ListParam():
            rendered = _render_type_param(
                param.param,
                extension_version=extension_version,
                qualified_name=qualified_name,
            )
            return f"[{rendered}]"
        case TupleParam():
            params = ", ".join(
                _render_type_param(
                    item,
                    extension_version=extension_version,
                    qualified_name=qualified_name,
                )
                for item in param.params
            )
            return f"({params})"
        case _:
            return str(param)


def _render_type_row(
    row: Sequence[Type], *, extension_version: bool, qualified_name: bool
) -> str:
    """Render a comma-separated row of nested types."""
    return ", ".join(
        ty.render(
            extension_version=extension_version,
            qualified_name=qualified_name,
        )
        for ty in row
    )


# ----------------------------------------------
# --------------- Type -------------------------
# ----------------------------------------------


@dataclass(frozen=True)
class Sum(Type):
    """Algebraic sum-over-product type. Instances of this type correspond to
    tuples (products) over one of the `variant_rows` in the sum type, tagged by
    the index of the row.
    """

    variant_rows: Sequence[TypeRow]

    def __post_init__(self) -> None:
        if type(self.variant_rows) is not tuple or any(
            type(row) is not tuple for row in self.variant_rows
        ):
            object.__setattr__(
                self, "variant_rows", tuple(tuple(row) for row in self.variant_rows)
            )

    def _to_serial(self) -> stys.GeneralSum:
        return stys.GeneralSum(rows=[ser_it(row) for row in self.variant_rows])

    def as_tuple(self) -> Tuple:
        assert (
            len(self.variant_rows) == 1
        ), "Sum type must have exactly one row to be converted to a Tuple"
        return Tuple(*self.variant_rows[0])

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render this sum type."""
        if self == Bool:
            return "Bool"
        if self == Unit:
            return "Unit"
        if all(len(row) == 0 for row in self.variant_rows):
            return f"UnitSum({len(self.variant_rows)})"
        if len(self.variant_rows) == 1:
            row = _render_type_row(
                self.variant_rows[0],
                extension_version=extension_version,
                qualified_name=qualified_name,
            )
            return f"Tuple({row})"
        if len(self.variant_rows) == 2 and not self.variant_rows[0]:
            row = _render_type_row(
                self.variant_rows[1],
                extension_version=extension_version,
                qualified_name=qualified_name,
            )
            return f"Option({row})"
        if len(self.variant_rows) == 2:
            left, right = self.variant_rows
            rendered_left = comma_sep_str_paren(
                ty.render(
                    extension_version=extension_version,
                    qualified_name=qualified_name,
                )
                for ty in left
            )
            rendered_right = comma_sep_str_paren(
                ty.render(
                    extension_version=extension_version,
                    qualified_name=qualified_name,
                )
                for ty in right
            )
            return f"Either({rendered_left}, {rendered_right})"

        rendered_rows = ", ".join(
            "["
            + _render_type_row(
                row,
                extension_version=extension_version,
                qualified_name=qualified_name,
            )
            + "]"
            for row in self.variant_rows
        )
        return f"Sum([{rendered_rows}])"

    def __repr__(self) -> str:
        if self == Bool:
            return "Bool"
        elif self == Unit:
            return "Unit"
        elif all(len(row) == 0 for row in self.variant_rows):
            return f"UnitSum({len(self.variant_rows)})"
        elif len(self.variant_rows) == 1:
            return f"Tuple({comma_sep_repr(self.variant_rows[0])})"
        elif len(self.variant_rows) == 2 and len(self.variant_rows[0]) == 0:
            return f"Option({comma_sep_repr(self.variant_rows[1])})"
        elif len(self.variant_rows) == 2:
            left, right = self.variant_rows
            return f"Either(left={list(left)}, right={list(right)})"
        else:
            return f"Sum({[list(row) for row in self.variant_rows]})"

    def __str__(self) -> str:
        if self == Bool:
            return "Bool"
        elif self == Unit:
            return "Unit"
        elif all(len(row) == 0 for row in self.variant_rows):
            return f"UnitSum({len(self.variant_rows)})"
        elif len(self.variant_rows) == 1:
            return f"Tuple({comma_sep_str(self.variant_rows[0])})"
        elif len(self.variant_rows) == 2 and len(self.variant_rows[0]) == 0:
            return f"Option({comma_sep_str(self.variant_rows[1])})"
        elif len(self.variant_rows) == 2:
            left, right = self.variant_rows
            return f"Either({comma_sep_str_paren(left)}, {comma_sep_str_paren(right)})"
        else:
            return f"Sum({[list(row) for row in self.variant_rows]})"

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Sum) and self.variant_rows == other.variant_rows

    def type_bound(self) -> TypeBound:
        return TypeBound.join(*(t.type_bound() for r in self.variant_rows for t in r))

    def to_model(self) -> model.Term:
        variants = model.List(
            [model.List([typ.to_model() for typ in row]) for row in self.variant_rows]
        )
        return model.Apply("core.adt", (variants,))

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> Self:
        rows = tuple(
            tuple(ty._resolve_used_extensions(resolver, registry) for ty in row)
            for row in self.variant_rows
        )
        if all(
            new is old
            for new_row, old_row in zip(rows, self.variant_rows, strict=True)
            for new, old in zip(new_row, old_row, strict=True)
        ):
            return self
        # Preserve the concrete sum class, whose constructor may not accept rows.
        resolved = copy(self)
        object.__setattr__(resolved, "variant_rows", rows)
        return resolved


@dataclass(frozen=True, eq=False, repr=False)
class UnitSum(Sum):
    """Simple :class:`Sum` type with `size` variants of empty rows."""

    size: int = field(compare=False)

    def __init__(self, size: int):
        object.__setattr__(self, "size", size)
        super().__init__(variant_rows=((),) * size)

    def _to_serial(self) -> stys.UnitSum:  # type: ignore[override]
        return stys.UnitSum(size=self.size)

    def resolve(self, registry: ext.ExtensionRegistry) -> UnitSum:
        return self

    def __str__(self) -> str:
        return self.__repr__()


@dataclass(frozen=True, eq=False, repr=False)
class Tuple(Sum):
    """Product type with `tys` elements. Instances of this type correspond to
    :class:`Sum` with a single variant.
    """

    def __init__(self, *tys: Type):
        super().__init__((tys,))


@dataclass(frozen=True, eq=False, repr=False)
class Option(Sum):
    """Optional tuple of elements.

    Instances of this type correspond to :class:`Sum` with two variants.
    The second variant is the tuple of elements, the first is empty.
    """

    def __init__(self, *tys: Type):
        super().__init__(((), tys))


@dataclass(frozen=True, eq=False, repr=False)
class Either(Sum):
    """Two-variant tuple of elements.

    Instances of this type correspond to :class:`Sum` with a Left and a Right variant.

    In fallible contexts, the Right variant is used to represent success, and the
    Left variant is used to represent failure.
    """

    def __init__(self, left: Iterable[Type], right: Iterable[Type]):
        super().__init__((tuple(left), tuple(right)))


@dataclass(frozen=True)
class Variable(Type):
    """A type variable with a given bound, identified by index."""

    idx: int
    bound: TypeBound

    def _to_serial(self) -> stys.Variable:
        return stys.Variable(i=self.idx, b=self.bound)

    def type_bound(self) -> TypeBound:
        return self.bound

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render this type variable."""
        return repr(self)

    def __repr__(self) -> str:
        return f"${self.idx}"

    def to_model(self) -> model.Term:
        return model.Var(f"_{self.idx}")


@dataclass(frozen=True)
class RowVariable(Type):
    """A type variable standing in for a row of types, identified by index."""

    idx: int
    bound: TypeBound

    def _to_serial(self) -> stys.RowVar:
        return stys.RowVar(i=self.idx, b=self.bound)

    def type_bound(self) -> TypeBound:
        return self.bound

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render this row variable."""
        return repr(self)

    def __repr__(self) -> str:
        return f"${self.idx}"

    def to_model(self):
        return model.Splice(model.Var(f"_{self.idx}"))


@dataclass(frozen=True)
class USize(Type):
    """The Prelude unsigned size type."""

    def _to_serial(self) -> stys.USize:
        return stys.USize()

    def type_bound(self) -> TypeBound:
        return TypeBound.Copyable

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
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> Type:
        from hugr.std.prelude import PRELUDE_EXTENSION

        resolver.register(PRELUDE_EXTENSION)

        return self


@dataclass(frozen=True)
class Alias(Type):
    """Type alias."""

    name: str
    bound: TypeBound

    def _to_serial(self) -> stys.Alias:
        return stys.Alias(name=self.name, bound=self.bound)

    def type_bound(self) -> TypeBound:
        return self.bound

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render this type alias."""
        return repr(self)

    def __repr__(self) -> str:
        return self.name

    def to_model(self) -> model.Term:
        return model.Apply(self.name)


@dataclass(frozen=True)
class FunctionType(Type):
    """A function type, defined by input and output types."""

    input: TypeRow
    output: TypeRow

    def __post_init__(self) -> None:
        if type(self.input) is not tuple:
            object.__setattr__(self, "input", tuple(self.input))
        if type(self.output) is not tuple:
            object.__setattr__(self, "output", tuple(self.output))

    def type_bound(self) -> TypeBound:
        return TypeBound.Copyable

    def _to_serial(self) -> stys.FunctionType:
        return stys.FunctionType(
            input=ser_it(self.input),
            output=ser_it(self.output),
        )

    @classmethod
    def empty(cls) -> FunctionType:
        """Generate an empty function type.

        Example:
            >>> FunctionType.empty()
            FunctionType([], [])
        """
        return cls(input=(), output=())

    @classmethod
    def endo(cls, tys: TypeRow) -> FunctionType:
        """Function type with the same input and output types.

        Example:
            >>> FunctionType.endo([Qubit])
            FunctionType([Qubit], [Qubit])
        """
        return cls(input=tys, output=tys)

    def flip(self) -> FunctionType:
        """Return a new function type with input and output types swapped.

        Example:
            >>> FunctionType([Qubit], [Bool]).flip()
            FunctionType([Bool], [Qubit])
        """
        return FunctionType(input=self.output, output=self.input)

    def __repr__(self) -> str:
        return f"FunctionType({list(self.input)}, {list(self.output)})"

    def __str__(self) -> str:
        return f"{comma_sep_str(self.input)} -> {comma_sep_str(self.output)}"

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render this function type."""
        inputs = _render_type_row(
            self.input,
            extension_version=extension_version,
            qualified_name=qualified_name,
        )
        outputs = _render_type_row(
            self.output,
            extension_version=extension_version,
            qualified_name=qualified_name,
        )
        return f"{inputs} -> {outputs}"

    def to_model(self) -> model.Term:
        inputs = model.List([input.to_model() for input in self.input])
        outputs = model.List([output.to_model() for output in self.output])
        return model.Apply("core.fn", (inputs, outputs))

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> FunctionType:
        inputs = tuple(
            ty._resolve_used_extensions(resolver, registry) for ty in self.input
        )
        outputs = tuple(
            ty._resolve_used_extensions(resolver, registry) for ty in self.output
        )
        return FunctionType(inputs, outputs)


@dataclass(frozen=True)
class PolyFuncType(Type):
    """Polymorphic function type or type scheme. Defined by a list of type
    parameters that may appear in the :class:`FunctionType` body.
    """

    params: Sequence[TypeParam]
    body: FunctionType

    def __post_init__(self) -> None:
        if type(self.params) is not tuple:
            object.__setattr__(self, "params", tuple(self.params))

    def __repr__(self) -> str:
        return f"PolyFuncType(params={list(self.params)}, body={self.body!r})"

    def type_bound(self) -> TypeBound:
        return TypeBound.Copyable

    def _to_serial(self) -> stys.PolyFuncType:
        return stys.PolyFuncType(
            params=[p._to_serial_root() for p in self.params],
            body=self.body._to_serial(),
        )

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render this polymorphic function type."""
        params = ", ".join(
            _render_type_param(
                param,
                extension_version=extension_version,
                qualified_name=qualified_name,
            )
            for param in self.params
        )
        body = self.body.render(
            extension_version=extension_version,
            qualified_name=qualified_name,
        )
        return f"∀ {params}. {body}"

    def __str__(self) -> str:
        return f"∀ {comma_sep_str(self.params)}. {self.body!s}"

    @classmethod
    def empty(cls) -> PolyFuncType:
        """Generate an empty polymorphic function type.

        Example:
            >>> PolyFuncType.empty()
            PolyFuncType(params=[], body=FunctionType([], []))
        """
        return PolyFuncType(params=(), body=FunctionType.empty())

    def to_model(self) -> model.Term:
        # A `PolyFuncType` should not be a `Type`.
        error = "PolyFuncType used as a Type"
        raise TypeError(error)

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> Type:
        resolved_body = self.body._resolve_used_extensions(resolver, registry)
        new_params = [
            param._resolve_used_extensions(resolver, registry) for param in self.params
        ]

        return PolyFuncType(new_params, resolved_body)


@dataclass(frozen=True)
class ExtType(Type):
    """Extension type, defined by a type definition and type arguments."""

    type_def: ext.TypeDef
    args: Sequence[TypeArg] = ()

    def __post_init__(self) -> None:
        if type(self.args) is not tuple:
            object.__setattr__(self, "args", tuple(self.args))

    def type_bound(self) -> TypeBound:
        from hugr.ext import ExplicitBound, FromParamsBound

        match self.type_def.bound:
            case ExplicitBound(exp_bound):
                return exp_bound
            case FromParamsBound(indices):
                bounds: list[TypeBound] = []
                for idx in indices:
                    arg = self.args[idx]
                    if isinstance(arg, TypeTypeArg):
                        bounds.append(arg.ty.type_bound())
                return TypeBound.join(*bounds)

    def _to_serial(self) -> stys.Opaque:
        return self._to_opaque()._to_serial()

    def _to_opaque(self) -> Opaque:
        assert self.type_def._extension is not None, "Extension must be initialised."

        return Opaque(
            extension=self.type_def._extension.name,
            extension_version=self.type_def._extension.version,
            id=self.type_def.name,
            args=self.args,
            bound=self.type_bound(),
        )

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render this extension type."""
        name = self.type_def.qualified_name() if qualified_name else self.type_def.name
        rendered = name_w_args_render(
            name,
            self.args,
            extension_version=extension_version,
            qualified_name=qualified_name,
        )
        if extension_version:
            rendered += "@" + str(self.get_extension_version())
        return rendered

    def __str__(self) -> str:
        return name_w_args(self.type_def.name, self.args)

    def __eq__(self, value):
        # Ignore extra attributes on subclasses
        if isinstance(value, ExtType):
            return self.type_def == value.type_def and self.args == value.args
        return super().__eq__(value)

    def to_model(self) -> model.Term:
        return self._to_opaque().to_model()

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> Self:
        resolver.register(self.type_def.get_extension())
        new_args = tuple(
            arg._resolve_used_extensions(resolver, registry) for arg in self.args
        )
        if all(new is old for new, old in zip(new_args, self.args, strict=True)):
            return self
        # Preserve specialized types such as Array, which derive fields from args.
        resolved = copy(self)
        object.__setattr__(resolved, "args", new_args)
        return resolved

    def get_extension_version(self) -> Version:
        """Get the version of the extension associated with this type."""
        assert self.type_def._extension is not None, "Extension must be initialised."
        return self.type_def._extension.version


@dataclass(frozen=True)
class Opaque(Type):
    """An opaque type identified by `id`, with a required type bound.

    Type arguments and extension information are optional.
    """

    id: str
    bound: TypeBound
    args: Sequence[TypeArg] = ()
    extension: ExtensionId = ""
    extension_version: Version | None = None

    def __post_init__(self) -> None:
        if type(self.args) is not tuple:
            object.__setattr__(self, "args", tuple(self.args))

    def _to_serial(self) -> stys.Opaque:
        return stys.Opaque(
            extension=self.extension,
            extension_version=stys.to_semantic_version(self.extension_version),
            id=self.id,
            args=[arg._to_serial_root() for arg in self.args],
            bound=self.bound,
        )

    def type_bound(self) -> TypeBound:
        return self.bound

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render this opaque type."""
        name = (
            f"{self.extension}.{self.id}"
            if qualified_name and self.extension
            else self.id
        )
        rendered = name_w_args_render(
            name,
            self.args,
            extension_version=extension_version,
            qualified_name=qualified_name,
        )
        if extension_version and self.extension_version is not None:
            rendered += "@" + str(self.extension_version)
        return rendered

    def __str__(self) -> str:
        return name_w_args(self.id, self.args)

    def to_model(self) -> model.Term:
        # This cast is only necessary because `Type` can both be an
        # actual type or a row variable.
        args = [cast(model.Term, arg.to_model()) for arg in self.args]

        if self.extension_version is None:
            name = f"{self.extension}.{self.id}"
        else:
            name = f"{self.extension}.{self.id}@{self.extension_version}"

        return model.Apply(name, args)

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> Type:
        from hugr.ext import Extension, ExtensionRegistry

        if registry is not None:
            try:
                type_def = registry.get_extension(
                    self.extension, self.extension_version
                ).get_type(self.id)
            except (ExtensionRegistry.ExtensionNotFound, Extension.TypeNotFound):
                pass
            else:
                # Successfully got the type_def - resolve to ExtType
                return ExtType(type_def, self.args)._resolve_used_extensions(
                    resolver, registry
                )

        # Could not resolve to an ExtType - add to unresolved types
        new_args = [
            arg._resolve_used_extensions(resolver, registry) for arg in self.args
        ]
        new_type = Opaque(
            self.id,
            self.bound,
            new_args,
            self.extension,
            self.extension_version,
        )

        resolver.ensure_unresolved(self.extension)
        resolver.ensure_unresolved_type(self.extension, self.id, new_type)

        return new_type


@dataclass(frozen=True)
class _QubitDef(Type):
    def type_bound(self) -> TypeBound:
        return TypeBound.Linear

    def _to_serial(self) -> stys.Qubit:
        return stys.Qubit()

    def render(
        self, *, extension_version: bool = False, qualified_name: bool = False
    ) -> str:
        """Render the qubit type."""
        rendered = "prelude.qubit" if qualified_name else repr(self)
        if extension_version:
            from hugr.std.prelude import PRELUDE_EXTENSION

            rendered += "@" + str(PRELUDE_EXTENSION.version)
        return rendered

    def __repr__(self) -> str:
        return "Qubit"

    def to_model(self) -> model.Term:
        return model.Apply("prelude.qubit")

    def _resolve_used_extensions(
        self, resolver: UsedExtensionResolver, registry: ExtensionRegistry | None = None
    ) -> Type:
        from hugr.std.prelude import PRELUDE_EXTENSION

        resolver.register(PRELUDE_EXTENSION)
        return self


#: Qubit type.
Qubit = _QubitDef()
#: Boolean type (:class:`UnitSum` of size 2).
Bool = UnitSum(size=2)
#: Unit type (:class:`UnitSum` of size 1).
Unit = UnitSum(size=1)


@dataclass(frozen=True)
class ValueKind:
    """Dataflow value edges."""

    #: Type of the value.
    ty: Type

    def __repr__(self) -> str:
        return f"ValueKind({self.ty})"


@dataclass(frozen=True)
class ConstKind:
    """Static constant value edges."""

    #: Type of the constant.
    ty: Type

    def __repr__(self) -> str:
        return f"ConstKind({self.ty})"


@dataclass(frozen=True)
class FunctionKind:
    """Statically defined function edges."""

    #: Type of the function.
    ty: PolyFuncType

    def __repr__(self) -> str:
        return f"FunctionKind({self.ty})"


@dataclass(frozen=True)
class CFKind:
    """Control flow edges."""


@dataclass(frozen=True)
class OrderKind:
    """State order edges."""


#: The kind of a HUGR graph edge.
Kind = ValueKind | ConstKind | FunctionKind | CFKind | OrderKind


def get_first_sum(types: TypeRow) -> tuple[Sum, TypeRow]:
    """Check the first type in a row of types is a :class:`Sum`, returning it
    and the rest.

    Args:
        types: row of types.

    Raises:
        AssertionError: if the first type is not a :class:`Sum`.

    Example:
        >>> get_first_sum([UnitSum(3), Qubit])
        (UnitSum(3), [Qubit])
        >>> get_first_sum([Qubit, UnitSum(3)]) # doctest: +IGNORE_EXCEPTION_DETAIL
        Traceback (most recent call last):
        AssertionError: Expected Sum, got Qubit
    """
    (sum_, *other) = types
    assert isinstance(sum_, Sum), f"Expected Sum, got {sum_}"
    return sum_, other
