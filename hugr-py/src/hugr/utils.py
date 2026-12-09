"""Shared utility classes and functions."""

from collections.abc import Hashable, Iterable, Mapping, Sequence
from typing import TYPE_CHECKING, Protocol, TypeVar

if TYPE_CHECKING:
    from hugr.tys import TypeArg

# Type alias for json values.
# See <https://github.com/python/typing/issues/182#issuecomment-1320974824>
JsonType = str | int | float | bool | None | Mapping[str, "JsonType"] | list["JsonType"]

L = TypeVar("L", bound=Hashable)
R = TypeVar("R", bound=Hashable)


class NotBijection(Exception):
    """Initial map is not a bijection."""


S = TypeVar("S", covariant=True)


class SerCollection(Protocol[S]):
    """Protocol for serializable objects."""

    def _to_serial_root(self) -> S:
        """Convert to serializable root model."""
        ...  # pragma: no cover


class DeserCollection(Protocol[S]):
    """Protocol for deserializable objects."""

    def deserialize(self) -> S:
        """Deserialize from model."""
        ...  # pragma: no cover


def ser_it(it: Iterable[SerCollection[S]]) -> list[S]:
    """Serialize an iterable of serializable objects."""
    return [v._to_serial_root() for v in it]


def deser_it(it: Iterable[DeserCollection[S]]) -> list[S]:
    """Deserialize an iterable of deserializable objects."""
    return [v.deserialize() for v in it]


T = TypeVar("T")


def comma_sep_str(items: Iterable[T]) -> str:
    """Join items with commas and str."""
    return ", ".join(map(str, items))


def comma_sep_repr(items: Iterable[T]) -> str:
    """Join items with commas and repr."""
    return ", ".join(map(repr, items))


def comma_sep_str_paren(items: Iterable[T]) -> str:
    """Join items with commas and str, wrapping them in parentheses if more than one."""
    items = list(items)
    if len(items) == 0:
        return "()"
    elif len(items) == 1:
        return f"{items[0]}"
    else:
        return f"({comma_sep_str(items)})"


def comma_sep_repr_paren(items: Iterable[T]) -> str:
    """Join items with commas and repr, wrapping them in parentheses if more
    than one.
    """
    items = list(items)
    if len(items) == 0:
        return "()"
    elif len(items) == 1:
        return f"{items[0]}"
    else:
        return f"({comma_sep_repr(items)})"


def name_w_args(name: str, args: Sequence["TypeArg"]) -> str:
    """Helper to format a type name with type arguments."""
    if len(args) == 0:
        return name
    return f"{name}<{comma_sep_str(args)}>"


def name_w_args_render(
    name: str,
    args: Iterable["TypeArg"],
    *,
    extension_version: bool = False,
    qualified_name: bool = False,
) -> str:
    """Format a type name with recursively rendered type arguments."""
    args = list(args)
    if not args:
        return name
    rendered_args = (
        arg.render(
            extension_version=extension_version,
            qualified_name=qualified_name,
        )
        for arg in args
    )
    return f"{name}<{comma_sep_str(rendered_args)}>"
