"""The contract mutation gate, and the contract tasks it runs on."""

import importlib.util
from pathlib import Path

import pytest

from prattle.verifier import Obligation

ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / "tests" / "contracts"

spec = importlib.util.spec_from_file_location(
    "mutation_gate", ROOT / "scripts" / "mutation_gate.py"
)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


@pytest.mark.parametrize("path", sorted(CASES.glob("*.json")), ids=lambda p: p.stem)
def test_contract_task(path):
    report = gate.run(path, timeout_ms=10000)
    assert report["ok"], report


@pytest.mark.parametrize(
    "find,replace",
    [
        ("result != -1", "True"),  # contract text
        ("lo <= hi <= len(xs)", "True"),  # invariant
        ("decreases(hi - lo)", "decreases(0)"),
        ("not in the body", "x"),
        ("mid", "lo"),  # more than one match
        ("return mid", "return mid"),  # no change
        ("return mid", "return True"),  # type error
        ("return mid", "return ("),  # syntax error
    ],
)
def test_bad_edit_is_invalid_not_killed(find, replace):
    source = (CASES / "binary_search_strong.pr").read_text()
    mutant = {"function": "binary_search", "find": find, "replace": replace}
    assert gate.judge(source, mutant, 10000)[0] == "invalid"


def test_solver_timeout_is_not_a_kill(monkeypatch):
    def timeout(source, timeout_ms):
        ob = Obligation("clamp", "ensures", 1, "unsat", "unknown", "", "", None)
        raise gate.VerificationFailure(ob, "timeout")

    monkeypatch.setattr(gate, "verify_source", timeout)
    source = (CASES / "clamp_strong.pr").read_text()
    mutant = {"function": "clamp", "find": "return x", "replace": "return lo"}
    assert gate.judge(source, mutant, 1)[0] == "unknown"
