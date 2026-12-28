"""Differential checks for Lean's actual executable IR-to-VM path."""

import os
import shutil
from pathlib import Path

import pytest

from prattle.certified import kernel_check
from prattle.rich import CORE

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("PRATTLE_LEAN") or shutil.which("lean")
pytestmark = pytest.mark.skipif(not LEAN, reason="Lean 4.19.0 required")
CORE_TEXT = (ROOT / "prattle" / "RichVM.lean").read_text()


def test_signed_arithmetic_and_remainder_differential():
    out = [CORE_TEXT, "open PrattleRich"]
    names = set(CORE)
    for i, (a, b) in enumerate(
        (a, b) for a in (-100, -7, -1, 0, 1, 7, 100, 2**60) for b in (-5, -2, 1, 3)
    ):
        for op, value in (("div", a // b), ("mod", a % b)):
            name = f"differential_{op}_{i}"
            out.extend(
                [
                    f"theorem {name} : run (fromArgs []) (.bin .{op} (.lit (.int ({a}))) (.lit (.int ({b})))) = some (.int ({value})) := by decide",
                    f"#print axioms {name}",
                ]
            )
            names.add(name)
    assert kernel_check("\n".join(out), names, LEAN, 90) == len(names)


def test_bounds_and_fault_propagation_in_actual_target():
    out = [CORE_TEXT, "open PrattleRich"]
    names = set(CORE)
    xs = [-3, 0, 7]
    for i in range(-5, 6):
        v = f"some (.int ({xs[i]}))" if -len(xs) <= i < len(xs) else "none"
        name = f"index_case_{i + 5}"
        out.extend(
            [
                f"theorem {name} : run (fromArgs []) (.bin .get (.lit (.seq [(-3), 0, 7])) (.lit (.int ({i})))) = {v} := by decide",
                f"#print axioms {name}",
            ]
        )
        names.add(name)
    for name, term in (
        ("zero_division", "(.bin .div (.lit (.int 7)) (.lit (.int 0)))"),
        (
            "discarded_fault",
            "(.letE 1 (.bin .div (.lit (.int 7)) (.lit (.int 0))) (.lit (.int 42)))",
        ),
        ("bad_guard", "(.guard (.lit (.int 0)) (.lit (.int 42)))"),
    ):
        out.extend(
            [
                f"theorem {name} : run (fromArgs []) {term} = none := by decide",
                f"#print axioms {name}",
            ]
        )
        names.add(name)
    assert kernel_check("\n".join(out), names, LEAN, 90) == len(names)
