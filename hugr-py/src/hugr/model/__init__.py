"""Immutable HUGR model data structures.

Sequence arguments are normalized to tuples on construction; exact tuples are
retained as-is. Decoded models may safely share repeated terms.
Use :func:`dataclasses.replace` to construct modified models.
"""

import warnings
from collections.abc import Generator, Sequence
from dataclasses import dataclass, field
from enum import Enum

from semver import Version
from typing_extensions import deprecated

import hugr._hugr.model as rust
from hugr.tys import Visibility


def _current_version() -> Version:
    """Get the current version of the HUGR model."""
    (major, minor, patch) = rust.current_model_version()
    return Version(major=major, minor=minor, patch=patch)


# The current version of the HUGR model.
CURRENT_VERSION: Version = _current_version()


class Term:
    """A model term for static data such as types, constants and metadata."""

    def __str__(self) -> str:
        """Convert the term to its string representation."""
        return rust.term_to_string(self)

    @staticmethod
    def from_str(s: str) -> "Term":
        """Read the term from its string representation."""
        return rust.string_to_term(s)

    def to_list_parts(self) -> Generator["SeqPart"]:
        if isinstance(self, List):
            for part in self.parts:
                if isinstance(part, Splice):
                    yield from part.seq.to_list_parts()
                else:
                    yield part
        else:
            yield Splice(self)

    def to_tuple_parts(self) -> Generator["SeqPart"]:
        if isinstance(self, Tuple):
            for part in self.parts:
                if isinstance(part, Splice):
                    yield from part.seq.to_tuple_parts()
                else:
                    yield part
        else:
            yield Splice(self)


@dataclass(frozen=True)
class Wildcard(Term):
    """Standin for any term."""


@dataclass(frozen=True)
class Var(Term):
    """Local variable, identified by its name."""

    name: str


@dataclass(frozen=True)
class Apply(Term):
    """Symbol application."""

    symbol: str
    args: Sequence[Term] = ()

    def __post_init__(self):
        if type(self.args) is not tuple:
            object.__setattr__(self, "args", tuple(self.args))


@dataclass(frozen=True)
class Splice:
    """A sequence spliced into the parent sequence."""

    seq: Term


SeqPart = Term | Splice


@dataclass(frozen=True)
class List(Term):
    """List of static data."""

    parts: Sequence[SeqPart] = ()

    def __post_init__(self):
        if type(self.parts) is not tuple:
            object.__setattr__(self, "parts", tuple(self.parts))


@dataclass(frozen=True)
class Tuple(Term):
    """Tuple of static data."""

    parts: Sequence[SeqPart] = ()

    def __post_init__(self):
        if type(self.parts) is not tuple:
            object.__setattr__(self, "parts", tuple(self.parts))


@dataclass(frozen=True)
class Literal(Term):
    """Static literal value."""

    value: str | float | int | bytes


@deprecated("Lift functions to toplevel")
@dataclass(frozen=True)
class Func(Term):
    """Function constant."""

    region: "Region"


@dataclass(frozen=True)
class Param:
    """A parameter to a Symbol."""

    name: str
    type: Term

    def __str__(self):
        """Convert the parameter to its string representation."""
        return rust.param_to_string(self)

    @staticmethod
    def from_str(s: str) -> "Param":
        """Read the parameter from its string representation."""
        return rust.string_to_param(s)


@dataclass(frozen=True)
class Symbol:
    """A named symbol.

    Attributes:
        name: The name of the symbol.
        visibility: The visibility of the symbol.
        params: The parameters of the symbol.
        constraints: The constraints on the symbol's parameters.
        signature: The signature of the symbol.
        version: The extension version where this symbol was declared, if any.
    """

    name: str
    visibility: Visibility
    params: Sequence[Param] = ()
    constraints: Sequence[Term] = ()
    signature: Term = field(default_factory=Wildcard)
    version: Version | None = None

    def __post_init__(self):
        if type(self.params) is not tuple:
            object.__setattr__(self, "params", tuple(self.params))
        if type(self.constraints) is not tuple:
            object.__setattr__(self, "constraints", tuple(self.constraints))

    def __str__(self):
        """Convert the symbol to its string representation."""
        return rust.symbol_to_string(self)

    @staticmethod
    def from_str(s: str) -> "Symbol":
        """Read the symbol from its string representation."""
        return rust.string_to_symbol(s)


class Op:
    """The operation of a node."""

    def symbol_name(self) -> str | None:
        """Returns name of the symbol introduced by this node, if any."""
        return None


@dataclass(frozen=True)
class InvalidOp(Op):
    """Invalid operation intended to serve as a placeholder."""


@dataclass(frozen=True)
class Dfg(Op):
    """Dataflow graph."""


@dataclass(frozen=True)
class Cfg(Op):
    """Control flow graph."""


@dataclass(frozen=True)
class Block(Op):
    """Basic block in a control flow graph."""


@dataclass(frozen=True)
class DefineFunc(Op):
    """Function definition."""

    symbol: Symbol

    def symbol_name(self) -> str | None:
        return self.symbol.name


@dataclass(frozen=True)
class DeclareFunc(Op):
    """Function declaration."""

    symbol: Symbol

    def symbol_name(self) -> str | None:
        return self.symbol.name


@dataclass(frozen=True)
class CustomOp(Op):
    """Custom operation."""

    operation: Term


@dataclass(frozen=True)
class DefineAlias(Op):
    """Alias definition."""

    symbol: Symbol
    value: Term

    def symbol_name(self) -> str | None:
        return self.symbol.name


@dataclass(frozen=True)
class DeclareAlias(Op):
    """Alias declaration."""

    symbol: Symbol

    def symbol_name(self) -> str | None:
        return self.symbol.name


@dataclass(frozen=True)
class TailLoop(Op):
    """Tail-controlled loop operation."""


@dataclass(frozen=True)
class Conditional(Op):
    """Conditional branch operation."""


@dataclass(frozen=True)
class DeclareConstructor(Op):
    """Constructor declaration."""

    symbol: Symbol

    def symbol_name(self) -> str | None:
        return self.symbol.name


@dataclass(frozen=True)
class DeclareOperation(Op):
    """Operation declaration."""

    symbol: Symbol

    def symbol_name(self) -> str | None:
        return self.symbol.name


@dataclass(frozen=True)
class Import(Op):
    """Import operation."""

    name: str
    version: Version | None = None

    def symbol_name(self) -> str | None:
        return self.name


@dataclass(frozen=True)
class Node:
    """A node in a hugr graph."""

    operation: Op = field(default_factory=lambda: InvalidOp())
    inputs: Sequence[str] = ()
    outputs: Sequence[str] = ()
    regions: Sequence["Region"] = ()
    meta: Sequence[Term] = ()
    signature: Term | None = None

    def __post_init__(self):
        if type(self.inputs) is not tuple:
            object.__setattr__(self, "inputs", tuple(self.inputs))
        if type(self.outputs) is not tuple:
            object.__setattr__(self, "outputs", tuple(self.outputs))
        if type(self.regions) is not tuple:
            object.__setattr__(self, "regions", tuple(self.regions))
        if type(self.meta) is not tuple:
            object.__setattr__(self, "meta", tuple(self.meta))

    def __str__(self) -> str:
        return rust.node_to_string(self)


class RegionKind(Enum):
    """The kind of a hugr region."""

    DATA_FLOW = 0
    CONTROL_FLOW = 1
    MODULE = 2

    def __repr__(self) -> str:
        return str(self)


@dataclass(frozen=True)
class Region:
    """A hugr region containing an unordered collection of nodes."""

    kind: RegionKind = RegionKind.DATA_FLOW
    sources: Sequence[str] = ()
    targets: Sequence[str] = ()
    children: Sequence[Node] = ()
    meta: Sequence[Term] = ()
    signature: Term | None = None

    def __post_init__(self):
        if type(self.sources) is not tuple:
            object.__setattr__(self, "sources", tuple(self.sources))
        if type(self.targets) is not tuple:
            object.__setattr__(self, "targets", tuple(self.targets))
        if type(self.children) is not tuple:
            object.__setattr__(self, "children", tuple(self.children))
        if type(self.meta) is not tuple:
            object.__setattr__(self, "meta", tuple(self.meta))

    def __str__(self):
        """Convert the region to its string representation."""
        return rust.region_to_string(self)

    @staticmethod
    def from_str(s: str) -> "Region":
        """Read the region from its string representation."""
        return rust.string_to_region(s)


@dataclass(frozen=True)
class Module:
    """A top level hugr module."""

    root: Region

    def __str__(self):
        """Convert the module to its string representation."""
        return rust.module_to_string(self)

    @staticmethod
    def from_str(s: str) -> "Module":
        """Read the module from its string representation."""
        return rust.string_to_module(s)


@dataclass(frozen=True)
class Package:
    """A sequence of hugr modules."""

    modules: Sequence[Module]

    def __post_init__(self):
        if type(self.modules) is not tuple:
            object.__setattr__(self, "modules", tuple(self.modules))

    def __str__(self):
        """Convert the package into its string representation."""
        return rust.package_to_string(self)

    def __bytes__(self):
        """Convert the package into its binary representation."""
        return rust.package_to_bytes(self)

    @staticmethod
    def from_str(s: str) -> "Package":
        """Read a package from its string representation."""
        return rust.string_to_package(s)

    @staticmethod
    def from_bytes(b: bytes) -> "Package":
        """Read a package from its binary representation."""
        package, suffix = rust.bytes_to_package(b)
        if suffix:
            warnings.warn(
                "Binary encoding of model Package contains extra bytes: ignoring them.",
                stacklevel=2,
            )
        return package

    @property
    def version(self) -> Version:
        """Returns the model version used to encode this package."""
        return CURRENT_VERSION
