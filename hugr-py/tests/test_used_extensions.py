# ruff: noqa: I001

from pathlib import Path

import hugr
from hugr.ext import UsedExtensionResolver, ExtensionRegistry
from hugr.package import Package
import hugr.ops as ops
import hugr.tys as tys
from hugr import Hugr, ext, val

from hugr.build import Dfg
from hugr.std.collections.list import List
from hugr.std.float import FLOAT_TYPES_EXTENSION
from hugr.std.int import CONVERSIONS_EXTENSION, INT_T, INT_TYPES_EXTENSION
from hugr.std import _std_extensions
import pytest

from .conftest import H, QUANTUM_EXT, TEST_EXT, TEST_TYPE_OPAQUE, TEST_OP_OPAQUE


def test_std_extensions_match_json_defs() -> None:
    """The standard registry must include every bundled JSON extension."""
    json_defs = Path(hugr.std.__file__).parent / "_json_defs"
    bundled_extensions = {
        ".".join(path.relative_to(json_defs).with_suffix("").parts)
        for path in json_defs.rglob("*.json")
    }
    assert bundled_extensions == set(_std_extensions().ids())


def test_extension_ops() -> None:
    h = Dfg(tys.Qubit)
    (q,) = h.inputs()

    h_node = h.add(H(q))
    h.set_outputs(h_node.out(0))

    op_exts = h.hugr[h_node].op.used_extensions().ids()
    assert set(op_exts) == {QUANTUM_EXT.name, FLOAT_TYPES_EXTENSION.name, "prelude"}

    exts = h.hugr.used_extensions().ids()
    assert set(exts) == {QUANTUM_EXT.name, FLOAT_TYPES_EXTENSION.name, "prelude"}


def test_core_ops() -> None:
    h = Dfg(INT_T, tys.Bool)
    a, b = h.inputs()

    tuple_n = h.add(ops.MakeTuple()(a, b))
    h.set_outputs(tuple_n.out(0))

    op_exts = h.hugr[tuple_n].op.used_extensions().ids()
    assert set(op_exts) == {INT_TYPES_EXTENSION.name, "prelude"}

    exts = h.hugr.used_extensions().ids()
    assert set(exts) == {INT_TYPES_EXTENSION.name, "prelude"}


def test_transitive_extension_dependencies() -> None:
    op = ops.ExtOp(CONVERSIONS_EXTENSION.get_op("itousize"), args=[])
    exts = op.used_extensions().ids()
    assert CONVERSIONS_EXTENSION.name in exts
    assert FLOAT_TYPES_EXTENSION.name in exts


def test_func_calls() -> None:
    h = Dfg(tys.Bool)
    [a] = h.inputs()

    f_decl = h.module_root_builder().declare_function(
        "f",
        tys.PolyFuncType(
            params=[tys.TypeTypeParam(bound=tys.TypeBound.Copyable)],
            body=tys.FunctionType([tys.Qubit], []),
        ),
    )

    call = h.call(
        f_decl,
        a,
        instantiation=tys.FunctionType([tys.Qubit], []),
        type_args=[tys.TypeTypeArg(INT_T)],
    )
    h.set_outputs()

    op_exts = h.hugr[call].op.used_extensions().ids()
    assert set(op_exts) == {INT_TYPES_EXTENSION.name, "prelude"}

    exts = h.hugr.used_extensions().ids()
    assert set(exts) == {INT_TYPES_EXTENSION.name, "prelude"}


def test_type_arguments() -> None:
    list_ty = List(tys.Qubit)
    h = Dfg(list_ty)
    (items,) = h.inputs()
    h.set_outputs(items)

    exts = h.hugr.used_extensions().ids()
    assert set(exts) == {hugr.std.collections.list.EXTENSION.name, "prelude"}


def test_resolving_nested_signature_does_not_mutate_shared_types() -> None:
    nested = List(tys.Option(TEST_TYPE_OPAQUE))
    inputs = [nested]
    signature = tys.FunctionType.endo(inputs)
    inputs.clear()
    extension = ext.Extension("test.shared_signature", ext.Version(0, 1, 0))
    definition = extension.add_op_def(
        ext.OpDef(
            name="op",
            description="Operation with a shared default signature",
            signature=ext.OpDefSig(signature),
        )
    )
    op = definition.instantiate()
    registry = ExtensionRegistry.from_extensions([TEST_EXT])

    resolved = op._resolve_used_extensions(UsedExtensionResolver(), registry)

    assert op.outer_signature() is signature
    assert signature.input == signature.output == (nested,)
    assert isinstance(nested.ty, tys.Option)
    assert nested.ty.variant_rows[1][0] is TEST_TYPE_OPAQUE
    (resolved_list,) = resolved.outer_signature().input
    assert isinstance(resolved_list, List)
    assert isinstance(resolved_list.ty, tys.Option)
    assert isinstance(resolved_list.ty.variant_rows[1][0], tys.ExtType)


def test_resolving_an_operation_leaves_shared_type_rows_unchanged() -> None:
    signature = tys.FunctionType.endo((TEST_TYPE_OPAQUE,))
    op = ops.DFG(signature.input, signature.output)
    assert op.inputs is signature.input
    registry = ExtensionRegistry.from_extensions([TEST_EXT])

    op._resolve_used_extensions(UsedExtensionResolver(), registry)

    assert signature.input == signature.output == (TEST_TYPE_OPAQUE,)
    assert isinstance(op.inputs[0], tys.ExtType)
    assert op.inputs == op.outputs


def test_op_signature_contains_same_extension() -> None:
    """Test that used_extensions() works when an op's signature contains
    types from the same extension as the operation itself.

    Regression test for https://github.com/Quantinuum/hugr/issues/2829
    """

    # Create an extension with a custom type
    my_ext = ext.Extension("test.self_referential", ext.Version(0, 1, 0))
    my_type_def = my_ext.add_type_def(
        ext.TypeDef(
            name="MyType",
            description="A custom type",
            params=[],
            bound=ext.ExplicitBound(tys.TypeBound.Copyable),
        )
    )

    # Create an ExtType from this extension's type definition
    my_type = tys.ExtType(my_type_def, args=[])

    # Add an operation to the same extension that uses MyType in its signature
    my_ext.add_op_def(
        ext.OpDef(
            name="ProcessMyType",
            description="An operation that uses MyType",
            signature=ext.OpDefSig(tys.FunctionType([my_type], [my_type])),
        )
    )

    # Create an ExtOp from this definition
    op = ops.ExtOp(my_ext.get_op("ProcessMyType"), args=[])

    # This would have failed with ExtensionRegistry.ExtensionExists before the fix
    # because the signature contains my_type (from my_ext) and we also add my_ext
    exts = op.used_extensions()
    assert my_ext.name in exts.ids()


def test_extension_from_json_resolves_types() -> None:
    """Resolve opaque types throughout a deserialized extension definition."""
    extension = ext.Extension("test.from_json", ext.Version(0, 1, 0))
    extension.add_type_def(
        ext.TypeDef(
            name="Container",
            description="A type parameterized by a constant.",
            params=[tys.ConstParam(TEST_TYPE_OPAQUE)],
            bound=ext.ExplicitBound(tys.TypeBound.Copyable),
        )
    )
    extension.add_op_def(
        ext.OpDef(
            name="Make",
            description="Return the referenced type.",
            signature=ext.OpDefSig(tys.FunctionType([], [TEST_TYPE_OPAQUE])),
        )
    )
    registry = ext.ExtensionRegistry.from_extensions([TEST_EXT])

    loaded = ext.Extension.from_json(extension.to_json(), registry)

    signature = loaded.get_op("Make").signature.poly_func
    assert signature is not None
    assert isinstance(signature.body.output[0], tys.ExtType)
    [param] = loaded.get_type("Container").params
    assert isinstance(param, tys.ConstParam)
    assert isinstance(param.ty, tys.ExtType)


@pytest.mark.parametrize(
    ("typ", "extensions"),
    [
        # Opaque type
        (TEST_TYPE_OPAQUE, [TEST_EXT]),
        (tys.Sum([[TEST_TYPE_OPAQUE], [tys.Bool]]), [TEST_EXT]),
        (tys.Tuple(TEST_TYPE_OPAQUE, tys.Bool), [TEST_EXT]),
        (tys.Option(TEST_TYPE_OPAQUE), [TEST_EXT]),
        (tys.Either([TEST_TYPE_OPAQUE], [tys.Bool]), [TEST_EXT]),
        (tys.UnitSum(3), []),
        (tys.FunctionType([TEST_TYPE_OPAQUE], [tys.Bool]), [TEST_EXT]),
        (
            tys.PolyFuncType(
                [tys.FloatParam()], tys.FunctionType([TEST_TYPE_OPAQUE], [tys.Bool])
            ),
            [TEST_EXT],
        ),
        (tys.Variable(0, tys.TypeBound.Copyable), []),
        (tys.RowVariable(0, tys.TypeBound.Copyable), []),
        (tys.Alias("MyAlias", tys.TypeBound.Copyable), []),
    ],
)
def test_type_resolution(typ: tys.Type, extensions: list[ext.Extension]) -> None:
    """Test that Opaque types are tracked and resolved correctly."""
    resolver = UsedExtensionResolver()
    _ = typ._resolve_used_extensions(resolver)
    result = resolver.result()

    for extension in extensions:
        assert extension.name in result.unresolved_extensions
    if extensions:
        assert (TEST_EXT.name, "TestType") in result.unresolved_types
    assert not result.unresolved_ops

    test_registry = ext.ExtensionRegistry()
    for extension in extensions:
        test_registry.register(extension)
    resolver = UsedExtensionResolver()
    _ = typ._resolve_used_extensions(resolver, test_registry)
    result = resolver.result()
    for extension in extensions:
        assert extension.name in result.used_extensions.ids()
    assert not result.unresolved_types
    assert not result.unresolved_ops


@pytest.mark.parametrize(
    ("arg", "extensions"),
    [
        (tys.TypeTypeArg(TEST_TYPE_OPAQUE), [TEST_EXT]),
        (tys.ListArg([tys.TypeTypeArg(TEST_TYPE_OPAQUE)]), [TEST_EXT]),
        (
            tys.TupleArg([tys.TypeTypeArg(TEST_TYPE_OPAQUE), tys.BoundedNatArg(5)]),
            [TEST_EXT],
        ),
        (
            tys.ListConcatArg([tys.ListArg([tys.TypeTypeArg(TEST_TYPE_OPAQUE)])]),
            [TEST_EXT],
        ),
        (
            tys.TupleConcatArg([tys.TupleArg([tys.TypeTypeArg(TEST_TYPE_OPAQUE)])]),
            [TEST_EXT],
        ),
        (tys.VariableArg(0, tys.ConstParam(TEST_TYPE_OPAQUE)), [TEST_EXT]),
        (tys.BoundedNatArg(42), []),
        (tys.StringArg("hello"), []),
        (tys.FloatArg(3.14), []),
        (tys.BytesArg(b"bytes"), []),
    ],
)
def test_type_arg_resolution(arg: tys.TypeArg, extensions: list[ext.Extension]) -> None:
    """Test that type arguments are tracked and resolved correctly."""
    resolver = UsedExtensionResolver()
    _ = arg._resolve_used_extensions(resolver)
    result = resolver.result()
    for extension in extensions:
        assert extension.name in result.unresolved_extensions
    if extensions:
        assert (TEST_EXT.name, "TestType") in result.unresolved_types
    assert not result.unresolved_ops

    test_registry = ext.ExtensionRegistry()
    for extension in extensions:
        test_registry.register(extension)
    resolver = UsedExtensionResolver()
    _ = arg._resolve_used_extensions(resolver, test_registry)
    result = resolver.result()
    for extension in extensions:
        assert extension.name in result.used_extensions.ids()
    assert not result.unresolved_types
    assert not result.unresolved_ops


@pytest.mark.parametrize(
    ("param", "extensions"),
    [
        (tys.ListParam(tys.ConstParam(TEST_TYPE_OPAQUE)), [TEST_EXT]),
        (
            tys.TupleParam([tys.ConstParam(TEST_TYPE_OPAQUE), tys.BoundedNatParam()]),
            [TEST_EXT],
        ),
        (tys.ConstParam(TEST_TYPE_OPAQUE), [TEST_EXT]),
        (tys.TypeTypeParam(tys.TypeBound.Copyable), []),
        (tys.BoundedNatParam(100), []),
        (tys.StringParam(), []),
        (tys.FloatParam(), []),
        (tys.BytesParam(), []),
    ],
)
def test_type_param_resolution(
    param: tys.TypeParam, extensions: list[ext.Extension]
) -> None:
    """Test that type parameters are tracked and resolved correctly."""
    resolver = UsedExtensionResolver()
    _ = param._resolve_used_extensions(resolver)
    result = resolver.result()
    for extension in extensions:
        assert extension.name in result.unresolved_extensions
    if extensions:
        assert (TEST_EXT.name, "TestType") in result.unresolved_types
    assert not result.unresolved_ops

    test_registry = ext.ExtensionRegistry()
    for extension in extensions:
        test_registry.register(extension)
    resolver = UsedExtensionResolver()
    _ = param._resolve_used_extensions(resolver, test_registry)
    result = resolver.result()
    for extension in extensions:
        assert extension.name in result.used_extensions.ids()
    assert not result.unresolved_types
    assert not result.unresolved_ops


@pytest.mark.parametrize(
    ("op", "extensions"),
    [
        (TEST_OP_OPAQUE, [TEST_EXT]),
        (ops.MakeTuple([TEST_TYPE_OPAQUE]), [TEST_EXT]),
        (ops.UnpackTuple([TEST_TYPE_OPAQUE]), [TEST_EXT]),
        (ops.Tag(0, tys.Sum([[TEST_TYPE_OPAQUE], []])), [TEST_EXT]),
        (ops.LoadConst(TEST_TYPE_OPAQUE), [TEST_EXT]),
        (ops.Conditional(tys.Sum([[TEST_TYPE_OPAQUE], []]), [tys.Bool]), [TEST_EXT]),
        (ops.Case([TEST_TYPE_OPAQUE]), [TEST_EXT]),
        (ops.TailLoop([TEST_TYPE_OPAQUE], [tys.Bool]), [TEST_EXT]),
        (ops.DFG([TEST_TYPE_OPAQUE]), [TEST_EXT]),
        (ops.CFG([TEST_TYPE_OPAQUE]), [TEST_EXT]),
        (ops.DataflowBlock([TEST_TYPE_OPAQUE]), [TEST_EXT]),
        (ops.ExitBlock([TEST_TYPE_OPAQUE]), [TEST_EXT]),
        (ops.FuncDefn("test_fn", [TEST_TYPE_OPAQUE]), [TEST_EXT]),
        (
            ops.FuncDecl(
                "test_fn",
                tys.PolyFuncType([], tys.FunctionType([TEST_TYPE_OPAQUE], [])),
            ),
            [TEST_EXT],
        ),
        (ops.CallIndirect(tys.FunctionType([TEST_TYPE_OPAQUE], [])), [TEST_EXT]),
        (ops.AliasDefn("MyAlias", TEST_TYPE_OPAQUE), [TEST_EXT]),
    ],
)
def test_op_resolution(op: ops.Op, extensions: list[ext.Extension]) -> None:
    """Test that ops are tracked and resolved correctly."""
    resolver = UsedExtensionResolver()
    _ = op._resolve_used_extensions(resolver)
    result = resolver.result()

    for extension in extensions:
        assert extension.name in result.unresolved_extensions

    if isinstance(op, ops.Custom):
        assert (op.extension, op.op_name) in result.unresolved_ops
        assert not result.unresolved_types
    elif extensions:
        assert not result.unresolved_ops
        assert (TEST_EXT.name, "TestType") in result.unresolved_types
    else:
        assert not result.unresolved_ops
        assert not result.unresolved_types

    test_ext_registry = ext.ExtensionRegistry()
    for extension in extensions:
        test_ext_registry.register(extension)
    resolver = UsedExtensionResolver()
    _ = op._resolve_used_extensions(resolver, test_ext_registry)
    result = resolver.result()
    for extension in extensions:
        assert extension.name in result.used_extensions.ids()
    assert not result.unresolved_ops
    assert not result.unresolved_types


@pytest.mark.parametrize(
    ("value", "extensions"),
    [
        (val.Sum(0, tys.Sum([[TEST_TYPE_OPAQUE], []]), []), [TEST_EXT]),
        (val.Tuple(val.TRUE), []),
        (val.Some(val.TRUE), []),
        (val.None_(TEST_TYPE_OPAQUE), [TEST_EXT]),
        (val.Left([], [TEST_TYPE_OPAQUE]), [TEST_EXT]),
        (val.Right([TEST_TYPE_OPAQUE], []), [TEST_EXT]),
        (val.UnitSum(0, 3), []),
        (val.Extension("test", TEST_TYPE_OPAQUE, {}), [TEST_EXT]),
    ],
)
def test_value_resolution(value: val.Value, extensions: list[ext.Extension]) -> None:
    """Test that values are tracked and resolved correctly."""
    resolver = UsedExtensionResolver()
    value._resolve_used_extensions_inplace(resolver)
    result = resolver.result()
    for extension in extensions:
        assert extension.name in result.unresolved_extensions

    # Reset the value for the second test by creating a fresh copy
    test_ext_registry = ext.ExtensionRegistry()
    for extension in extensions:
        test_ext_registry.register(extension)
    resolver = UsedExtensionResolver()
    value._resolve_used_extensions_inplace(resolver, test_ext_registry)
    result = resolver.result()
    for extension in extensions:
        assert extension.name in result.used_extensions.ids()


def test_hugr_with_opaque_type_resolve() -> None:
    """Test that Hugr.used_extensions can resolve opaque types."""
    # Create a DFG with the opaque type
    h = Dfg(TEST_TYPE_OPAQUE)
    (inp,) = h.inputs()
    h.set_outputs(inp)

    # Without resolve_from, unresolved extensions are tracked
    result_no_resolve = h.hugr.used_extensions()
    assert TEST_EXT.name in result_no_resolve.unresolved_extensions

    # With resolve_from, should work
    test_ext_registry = ext.ExtensionRegistry()
    test_ext_registry.register(TEST_EXT)
    exts = h.hugr.used_extensions(resolve_from=test_ext_registry)
    assert TEST_EXT.name in exts.used_extensions.ids()


def test_lower_funcs_resolve() -> None:
    """Test that extensions in `OpDef.lower_func`s are resolved correctly."""
    # A custom extension used by inside lower function.
    inner_op_def = ext.OpDef(
        name="InnerOp",
        description="inner custom op",
        signature=ext.OpDefSig(tys.FunctionType.endo([tys.Bool])),
    )
    inner_ext = ext.Extension(
        version=ext.Version(0, 1, 0),
        name="inner",
        types={},
    )
    inner_ext.add_op_def(inner_op_def)

    # Build a simple identity HUGR to use as a lowering implementation.
    dfg = Dfg(tys.Bool)
    [b] = dfg.inputs()
    b = dfg.add_op(inner_ext.get_op("InnerOp").instantiate(args=[]), b).out(0)
    dfg.set_outputs(b)
    lower_hugr = dfg.hugr

    # Wrap it in a FixedHugr lower function.
    fixed_hugr = ext.FixedHugr(extensions=[inner_ext.name], hugr=lower_hugr)

    # Build an extension whose op carries the lower_func.
    outer_op_def = ext.OpDef(
        name="OuterOp",
        description="outer op with lowering",
        signature=ext.OpDefSig(tys.FunctionType.endo([tys.Bool])),
        lower_funcs=[fixed_hugr],
    )
    outer_ext = ext.Extension(
        version=ext.Version(0, 1, 0),
        name="outer",
        types={},
    )
    outer_ext.add_op_def(outer_op_def)

    # Include the extension in a package and check that the lower func is resolved.
    package = Package(
        modules=[],
        extensions=[outer_ext],
    )
    used_exts = package.used_extensions()
    assert outer_ext.name in used_exts.used_extensions
    assert inner_ext.name in used_exts.used_extensions

    bytes = package.to_bytes()
    package = Package.from_bytes(bytes, extensions=used_exts.used_extensions)
    assert len(package.extensions[0].operations["OuterOp"].lower_funcs) == 1

    used_exts = package.used_extensions()
    assert outer_ext.name in used_exts.used_extensions.ids()
    assert inner_ext.name in used_exts.used_extensions.ids()


def test_default_resolution() -> None:
    """Loading a package without a resolve_from should resolve the standard
    and bundled extensions."""

    # Build an extension with a custom op
    op_def = ext.OpDef(
        name="CustomOp",
        description="outer op with lowering",
        signature=ext.OpDefSig(tys.FunctionType.endo([tys.Bool])),
    )
    extension = ext.Extension(
        version=ext.Version(0, 1, 0),
        name="outer",
        types={},
    )
    extension.add_op_def(op_def)

    # Build a HUGR with the custom op
    h = Dfg(tys.Bool)
    [b] = h.inputs()
    b = h.add_op(extension.get_op("CustomOp").instantiate(args=[]), b).out(0)
    h.set_outputs(b)

    # Include the extension in a package and check that the lower func is resolved.
    package = Package(
        modules=[h.hugr],
        extensions=[extension],
    )
    used_exts = package.used_extensions()
    assert extension.name in used_exts.used_extensions
    assert used_exts.unresolved_extensions == set()
    assert used_exts.unresolved_ops == {}
    assert used_exts.unresolved_types == {}

    bytes = package.to_bytes()

    # Load it as a Package and check that the op is resolved
    package = Package.from_bytes(bytes)
    assert len(package.extensions) == 1
    for _, data in package.modules[0].nodes():
        assert not isinstance(data.op, ops.Custom)
        if isinstance(data.op, ops.Custom):
            assert data.op.extension == extension.name
            assert data.op.op_name == op_def.name

    # Load it as a Hugr and check that the op is resolved
    hugr = Hugr.from_bytes(bytes)
    for _, data in hugr.nodes():
        assert not isinstance(data.op, ops.Custom)
        if isinstance(data.op, ops.Custom):
            assert data.op.extension == extension.name
            assert data.op.op_name == op_def.name


def test_packaged_versions_different_than_resolve_from() -> None:
    """Resolving extensions from a registry housing a newer, but compatible version than
    the packaged one should not fail.

    Regression test for https://github.com/Quantinuum/hugr/issues/3244."""

    # Two instances of the same extension with compatible versions
    ext_0_1_0 = ext.Extension("pytest.smoke", ext.Version(0, 1, 0))
    ext_0_1_1 = ext.Extension("pytest.smoke", ext.Version(0, 1, 1))

    h = Dfg(tys.Bool)
    h.set_outputs(*h.inputs())
    package = Package([h.hugr], extensions=[ext_0_1_0])

    exts = ExtensionRegistry.from_extensions([ext_0_1_1])

    used_exts = package.used_extensions(resolve_from=exts)
    resolved_ext = used_exts.used_extensions.get_extension("pytest.smoke")
    # There is no op using the newer extension, and the older one is packaged
    assert resolved_ext.version == ext.Version(0, 1, 0)


def test_registry_register_keeps_newest() -> None:
    ext_0_1_0 = ext.Extension("pytest.smoke", ext.Version(0, 1, 0))
    ext_0_1_1 = ext.Extension("pytest.smoke", ext.Version(0, 1, 1))

    exts = ExtensionRegistry.from_extensions([ext_0_1_1])

    assert exts.register(ext_0_1_0) is ext_0_1_1
