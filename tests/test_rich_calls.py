"""A callee's precondition is not an unchecked assumption at the call site."""

import os
import shutil

import pytest

from prattle import rich
from prattle.certified import kernel_check
from prattle.errors import PrattleError

LEAN = os.environ.get("PRATTLE_LEAN") or shutil.which("lean")
pytestmark = pytest.mark.skipif(not LEAN, reason="Lean 4.19.0 required")
SOURCE = """@requires(x >= 0)
@ensures(result == x + 1)
def increment(x: int) -> int:
    return x + 1

@requires(x >= 0)
@ensures(result == x + 2)
def twice(x: int) -> int:
    return increment(increment(x))
"""


def test_guarded_nested_calls_proved():
    text, _, names, _ = rich.generate(SOURCE)
    assert kernel_check(text, names, LEAN, 120) == len(names)


def test_caller_cannot_ignore_callee_requires(tmp_path):
    bad = SOURCE.replace(
        "@requires(x >= 0)\n@ensures(result == x + 2)", "@ensures(result == x + 2)"
    )
    out = tmp_path / "bad"
    with pytest.raises(PrattleError):
        rich.build(bad, out, LEAN, 30)
    assert not out.exists()
