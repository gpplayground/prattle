"""Kernel-checked quantified functional correctness of arbitrary-length maps."""

import os
import shutil
from pathlib import Path

import pytest

from prattle import rich
from prattle.errors import PrattleError

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("PRATTLE_LEAN") or shutil.which("lean")
pytestmark = pytest.mark.skipif(not LEAN, reason="Lean 4.19.0 required")
SOURCE = (ROOT / "examples" / "rich_transform.pr").read_text()


def test_quantified_transform_execution(tmp_path):
    out = tmp_path / "transform"
    record = rich.build(SOURCE, out, LEAN, 180)
    assert len(record["theorems"]) == len(rich.CORE) + 7
    assert rich.run(SOURCE, out, "increment_all", [[-5, 0, 2**80]], LEAN, 180) == [
        -4,
        1,
        2**80 + 1,
    ]


def test_mutated_transform_cannot_pass_kernel(tmp_path):
    mutant = SOURCE.replace("out.append(xs[i] + 1)", "out.append(xs[i] + 2)")
    out = tmp_path / "bad"
    with pytest.raises(PrattleError):
        rich.build(mutant, out, LEAN, 45)
    assert not out.exists()
