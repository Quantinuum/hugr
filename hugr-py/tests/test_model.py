from dataclasses import FrozenInstanceError, replace
from unittest.mock import patch

import pytest
from semver import Version

from hugr import model, tys
from hugr.build.cfg import Cfg
from hugr.ext import ExtensionRegistry
from hugr.model.load import ModelImport, ModelImportError
from hugr.package import Package
from hugr.std.int import INT_T


def test_symbol_version_text():
    symbol = model.Symbol.from_str("public ext.op@0.2.3 (core.fn [] [])")

    assert symbol.name == "ext.op"
    assert symbol.version == Version.parse("0.2.3")
    assert str(symbol) == "public ext.op@0.2.3 (core.fn [] [])"


def test_import_version_text():
    package = model.Package.from_str("(hugr 0)\n\n(mod)\n\n(import ext.op@0.2.3)")

    operation = package.modules[0].root.children[0].operation
    assert operation == model.Import("ext.op", Version.parse("0.2.3"))
    assert "(import ext.op@0.2.3)" in str(package)


def test_symbol_escaped_name_text_roundtrip():
    name = "tests.integration.test_basic.test_implicit_return.<locals>.ret"
    sig = model.Apply("core.fn", [model.List([]), model.List([])])
    symbol = model.Symbol(name, "Public", signature=sig)

    text = str(symbol)
    parsed = model.Symbol.from_str(text)

    assert parsed == symbol
    assert parsed.name == name


def test_package_escaped_name_text_roundtrip():
    name = "tests.integration.test_basic.test_implicit_return.<locals>.ret"
    source = f"""(hugr 0)

(mod)

(import core.fn)

(declare-func public r#"{name}"# (core.fn [] []))
"""

    text = str(model.Package.from_str(source))
    parsed = model.Package.from_str(text)
    operation = parsed.modules[0].root.children[1].operation

    assert str(parsed) == text
    assert operation.symbol_name() == name


def test_apply_escaped_name_text_roundtrip():
    name = "tests.integration.test_linear.test_return_call.<locals>.op"
    term = model.Apply(name)
    text = str(term)
    parsed = model.Term.from_str(text)

    assert parsed == term
    assert parsed.symbol == name


def _linked_function(
    name: str, sources: tuple[str, ...], targets: tuple[str, ...]
) -> model.Node:
    signature = tys.FunctionType(
        [tys.Bool] * len(sources), [tys.Bool] * len(targets)
    ).to_model()
    body = model.Region(sources=sources, targets=targets, signature=signature)
    return model.Node(
        model.DefineFunc(model.Symbol(name, "Public", signature=signature)),
        regions=(body,),
    )


def test_import_link_groups_are_scoped_to_each_function():
    sources = ("fanout", "fanin", "fanin", "pair", "unused_source")
    targets = ("fanin", "fanout", "fanout", "unused_target", "pair")
    module = model.Module(
        model.Region(
            kind=model.RegionKind.MODULE,
            children=tuple(
                _linked_function(name, sources, targets) for name in ("f", "g")
            ),
        )
    )
    [hugr] = Package.from_model(model.Package((module,))).modules

    expected = []
    for function in hugr.children(hugr.module_root):
        source, target = hugr.children(function)
        expected.extend(
            (source.out(src), target.inp(dst))
            for src, dst in [(0, 1), (0, 2), (1, 0), (2, 0), (3, 4)]
        )
    assert len(expected) == 10
    assert list(hugr.links()) == expected


@pytest.mark.parametrize("targets", [(), ("duplicate", "duplicate")])
def test_import_rejects_links_with_no_unique_endpoint(targets: tuple[str, ...]):
    function = _linked_function("f", ("duplicate", "duplicate"), targets)
    module = model.Module(
        model.Region(kind=model.RegionKind.MODULE, children=(function,))
    )
    with pytest.raises(
        ModelImportError, match="Link `0_duplicate` has multiple inputs and outputs"
    ):
        Package.from_model(model.Package((module,)))


@pytest.fixture
def block_model() -> tuple[model.Package, model.Node]:
    cfg = Cfg(tys.Qubit)
    entry = cfg.add_entry()
    entry.set_single_succ_outputs(*entry.inputs())
    cfg.branch_exit(entry[0])
    package = cfg.hugr.to_package().to_model()
    function = package.modules[0].root.children[0]
    cfg_node = function.regions[0].children[0]
    block = cfg_node.regions[0].children[0]
    return package, block


def _replace_block(package: model.Package, block: model.Node) -> model.Package:
    """In the (assumed single-DFG-block) package, replace the block with the given
    one."""
    module = package.modules[0]
    function = module.root.children[0]
    body = function.regions[0]
    cfg = body.children[0]
    cfg_region = replace(cfg.regions[0], children=[block])
    body = replace(body, children=[replace(cfg, regions=[cfg_region])])
    function = replace(function, regions=[body])
    root = replace(module.root, children=[function])
    return replace(package, modules=[replace(module, root=root)])


@pytest.mark.parametrize("region_count", [0, 2])
def test_block_import_requires_one_region(block_model, region_count: int):
    package, block = block_model
    package = _replace_block(
        package, replace(block, regions=list(block.regions) * region_count)
    )
    with pytest.raises(ModelImportError, match="expects a single dataflow region"):
        Package.from_model(package)


@pytest.mark.parametrize("outputs", [[], [tys.Qubit]])
def test_block_import_requires_sum_output(block_model, outputs: list[tys.Type]):
    package, block = block_model
    signature = model.Apply(
        "core.fn",
        [
            model.List([tys.Qubit.to_model()]),
            model.List([t.to_model() for t in outputs]),
        ],
    )
    package = _replace_block(
        package,
        replace(block, regions=[replace(block.regions[0], signature=signature)]),
    )
    with pytest.raises(
        ModelImportError, match="expects a sum as its first output type"
    ):
        Package.from_model(package)


def test_import_const(block_model):
    model_str = """(hugr 0)
(mod)

(define-func public example.const_literals
  (core.fn [] [prelude.usize prelude.string arithmetic.float.types.float64])
  (dfg [] [%0 %1 %2 %3]
   (signature (core.fn [] [prelude.usize
                           prelude.string
                           arithmetic.float.types.float64
                           arithmetic.float.types.float64
                          ]
              )
   )

   ((core.load_const prelude.string "hello") [] [%1]
    (signature (core.fn [] [prelude.string])))
   ((core.load_const prelude.usize 42) [] [%0]
    (signature (core.fn [] [prelude.usize])))
   ((core.load_const arithmetic.float.types.float64 3.14) [] [%2]
    (signature (core.fn [] [arithmetic.float.types.float64])))
   ((core.load_const 3.14) [] [%3]
    (signature (core.fn [] [arithmetic.float.types.float64])))
  )
)
"""
    # Shouldn't panic
    model.Package.from_str(model_str)


def test_model_constructors_freeze():
    """Asserts that the model is frozen, so mutated containers passed into model
    constructors must not influence already constructed models."""
    parts = [model.Literal(42)]
    args = [model.List(parts), model.Tuple(parts)]
    term = model.Apply("test.value", args)
    params = [model.Param("t", model.Apply("core.type"))]
    constraints = [model.Apply("core.nonlinear", [model.Var("t")])]
    symbol = model.Symbol("test.fn", "Public", params, constraints, term)
    links = ["link"]
    metadata = [term]
    nodes = [
        model.Node(model.DeclareFunc(symbol), links, links, meta=metadata),
    ]
    region = model.Region(
        kind=model.RegionKind.MODULE, sources=links, targets=links, children=nodes
    )
    regions = [region]
    node = model.Node(regions=regions)
    modules = [model.Module(region)]
    package = model.Package(modules)
    encoded = bytes(package)

    for sequence in (
        parts,
        args,
        params,
        constraints,
        links,
        metadata,
        nodes,
        regions,
        modules,
    ):
        sequence.clear()
    assert bytes(package) == encoded
    assert node.regions == (region,)
    assert term.args == (
        model.List((model.Literal(42),)),
        model.Tuple((model.Literal(42),)),
    )
    for obj, name in (
        (term, "args"),
        (symbol.params[0], "type"),
        (symbol, "signature"),
        (node, "regions"),
        (region, "children"),
        (package.modules[0], "root"),
        (package, "modules"),
    ):
        with pytest.raises(FrozenInstanceError):
            setattr(obj, name, None)


def test_decoded_model_sharing_is_immutable():
    term = model.Apply("test.shared", [model.List([model.Literal(42)])])
    source = model.Package(
        [model.Module(model.Region(kind=model.RegionKind.MODULE, meta=[term, term]))]
    )
    encoded = bytes(source)
    loaded = model.Package.from_bytes(encoded)
    first, second = loaded.modules[0].root.meta
    assert first == second
    assert first is second
    assert isinstance(first, model.Apply)
    assert first.args == (model.List((model.Literal(42),)),)


@pytest.mark.parametrize(
    "decode",
    [
        model.Package.from_bytes,
        lambda b: model.Package.from_str(str(model.Package.from_bytes(b))),
    ],
)
def test_decoded_model_sharing_load_scoped(decode):
    term = model.Apply("test.shared", [model.List([model.Literal(42)])])
    source = model.Package(
        [model.Module(model.Region(kind=model.RegionKind.MODULE, meta=[term]))]
    )
    encoded = bytes(source)
    (first,) = decode(encoded).modules[0].root.meta
    (other,) = decode(encoded).modules[0].root.meta
    assert first == other
    assert first is not other


@pytest.fixture
def importer() -> ModelImport:
    return ModelImport(
        model.Module(model.Region(kind=model.RegionKind.MODULE)), registry=None
    )


def test_cached_imports_share_immutable_types(importer):
    typ = model.Apply(
        "test.box",
        [model.List([model.Apply("test.element"), model.Apply("test.element")])],
    )
    signature = model.Apply("core.fn", [model.List([typ]), model.List([typ])])
    with patch.object(
        importer, "_import_extension_type", wraps=importer._import_extension_type
    ) as convert:
        first = importer.import_signature(signature)
        second = importer.import_signature(signature)
        # converted apply three times, but only for one of the signatures
        assert convert.call_count == 3
    assert first is second
    assert first.input[0] is first.output[0]
    (box,) = first.input
    assert isinstance(box, tys.Opaque)
    (group,) = box.args
    assert isinstance(group, tys.ListArg)
    e1, e2 = group.elems
    for e in (e1, e2):
        assert isinstance(e, tys.TypeTypeArg)
        assert isinstance(e.ty, tys.Opaque)
        with pytest.raises(FrozenInstanceError):
            e.ty.id = "changed"  # type: ignore[misc]
    assert isinstance(group.elems, tuple)
    row = importer.import_type_row(signature.args[0])
    assert row.pop() is box
    assert first.input == (box,)


def test_import_cache_respects_variable_bindings(importer):
    """The cache does not prevent rebinding the same variable names in different symbol
    regions."""
    row = model.List([model.Var("t"), model.Splice(model.Var("ts"))])
    signature = model.Apply("core.fn", [row, model.List()])
    type_param = model.Param("t", model.Apply("core.type"))
    row_param = model.Param("ts", model.Apply("core.list", [model.Apply("core.type")]))
    first = importer.enter_symbol(
        model.Symbol("first", "Public", [type_param, row_param], signature=signature)
    )
    importer.exit_symbol()
    second = importer.enter_symbol(
        model.Symbol(
            "second",
            "Public",
            [row_param, type_param],
            signature=signature,
        )
    )
    assert first.body.input == (
        tys.Variable(0, tys.TypeBound.Linear),
        tys.RowVariable(1, tys.TypeBound.Linear),
    )
    assert second.body.input == (
        tys.Variable(1, tys.TypeBound.Linear),
        tys.RowVariable(0, tys.TypeBound.Linear),
    )
    importer.exit_symbol()
    with pytest.raises(ModelImportError, match="Unknown variable"):
        importer.import_signature(signature)


def test_cached_imports_preserve_registered_definitions():
    extension = INT_T.type_def.get_extension()
    importer = ModelImport(
        model.Module(model.Region(kind=model.RegionKind.MODULE)),
        registry=ExtensionRegistry.from_extensions([extension]),
    )
    term = model.Apply("core.adt", [model.List([model.List([INT_T.to_model()])])])
    first = importer.import_type(term)
    second = importer.import_type(term)
    assert first is second
    assert isinstance(first, tys.Sum)
    nested = first.variant_rows[0][0]
    assert isinstance(nested, tys.ExtType)
    assert nested.type_def is INT_T.type_def
    assert isinstance(nested.args, tuple)
    assert importer.resolver.result().ids() == {extension.name}


def test_import_cache_distinguishes_literal_kinds_and_versions(importer):
    int_arg = importer.import_type_arg(model.Literal(1))
    float_arg = importer.import_type_arg(model.Literal(1.0))
    assert isinstance(int_arg, tys.BoundedNatArg)
    assert isinstance(float_arg, tys.FloatArg)
    first = importer.import_type(model.Apply("test.element@1.0.0"))
    second = importer.import_type(model.Apply("test.element@2.0.0"))
    assert isinstance(first, tys.Opaque)
    assert isinstance(second, tys.Opaque)
    assert first.extension_version == Version(1, 0, 0)
    assert second.extension_version == Version(2, 0, 0)
