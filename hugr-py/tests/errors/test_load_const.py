from __future__ import annotations

from hugr import envelope
from hugr.model.load import ModelImportError
from tests.errors.util import error_snap


# Not really underspecified, since the type is in the signature...
def test_underspecified(snapshot):
    try:
        const_env_str = """HUGRiHJv)@[](hugr 0)
(mod)

(define-func private _1 (core.fn [] [prelude.usize prelude.string])
  (dfg [] [%0]
   (signature (core.fn [] [prelude.usize]
              )
   )
   ((core.load_const 42) [] [%0]
    (signature (core.fn [] [prelude.usize])))
  )
)"""
        envelope.read_envelope_str(const_env_str)
    except ModelImportError as e:
        error_snap(str(e), snapshot)


def test_too_many_args(snapshot):
    try:
        const_env_str = """HUGRiHJv)@[](hugr 0)
(mod)

(define-func private _1 (core.fn [] [prelude.usize prelude.string])
  (dfg [] [%0]
   (signature (core.fn [] [prelude.usize]
              )
   )
   ((core.load_const foo bar 42) [] [%0]
    (signature (core.fn [] [prelude.usize])))
  )
)"""
        envelope.read_envelope_str(const_env_str)
    except ModelImportError as e:
        error_snap(str(e), snapshot)


def test_wrong_type(snapshot):
    try:
        const_env_str = """HUGRiHJv)@[](hugr 0)
(mod)

(define-func private _1 (core.fn [] [prelude.usize prelude.string])
  (dfg [] [%0]
   (signature (core.fn [] [prelude.usize]
              )
   )
   ((core.load_const prelude.string 42) [] [%0]
    (signature (core.fn [] [prelude.string])))
  )
)"""
        envelope.read_envelope_str(const_env_str)
    except ModelImportError as e:
        error_snap(str(e), snapshot)


def test_wrong_type2(snapshot):
    try:
        const_env_str = """HUGRiHJv)@[](hugr 0)
(mod)

(define-func private _1 (core.fn [] [prelude.usize prelude.string])
  (dfg [] [%0]
   (signature (core.fn [] [prelude.usize]
              )
   )
   ((core.load_const prelude.string 42) [] [%0]
    (signature (core.fn [] [prelude.usize])))
  )
)"""
        envelope.read_envelope_str(const_env_str)
    except ModelImportError as e:
        error_snap(str(e), snapshot)
