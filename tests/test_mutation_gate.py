"""The contract mutation gate, and the contract tasks it runs on."""

from pathlib import Path

import pytest

from prattle import mutation as gate
from prattle.verifier import Obligation

ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / "tests" / "contracts"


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


@pytest.mark.parametrize(
    ("find", "replace"),
    [
        ("x: int = 0\n", "x: int = 1 #"),
        ("return x", "prove(True)\n    return x"),
        (
            "return x",
            "return x\n\n@ensures(result == 1)\ndef added() -> int:\n    return 1",
        ),
        ("return x", "return x # comment only"),
    ],
)
def test_mutation_cannot_change_ast_proof_boundary(find, replace):
    source = "@ensures(result == 0)\ndef f() -> int:\n    x: int = 0\n    prove(x == 0)\n    return x\n"
    assert (
        gate.judge(source, {"function": "f", "find": find, "replace": replace}, 10000)[
            0
        ]
        == "invalid"
    )


def test_every_mutation_result_matches_expected_distribution():
    from collections import Counter

    stats = {"pass": Counter(), "fail": Counter()}
    for path in CASES.glob("*.json"):
        r = gate.run(path, 10000)
        assert r["ok"]
        stats[r["expect"]].update(m["status"] for m in r["mutants"])
    assert stats["pass"] == {"killed_by_contract": 10, "killed_elsewhere": 2}
    assert stats["fail"] == {
        "killed_by_contract": 2,
        "killed_elsewhere": 2,
        "survived": 8,
    }
