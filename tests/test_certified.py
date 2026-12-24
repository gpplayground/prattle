"""Tests of the actual Lean compiler and executable assurance mode."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest

from prattle.certified import (
    CORE_THEOREMS,
    certified_build,
    certified_check,
    certified_run,
    generate,
    kernel_check,
)
from prattle.errors import PrattleError

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("PRATTLE_LEAN") or shutil.which("lean")
lean_required = pytest.mark.skipif(not LEAN, reason="Lean 4.19.0 required")
SOURCE = (ROOT / "examples" / "certified_vm.pr").read_text()


def src(s):
    return textwrap.dedent(s).strip() + "\n"


SIMPLE = src("""
    @requires(x >= 0)
    @ensures(result == x + 1)
    def increment(x: int) -> int:
        return x + 1
""")


@lean_required
def test_actual_vm_compiler_kernel_checked():
    cp = subprocess.run(
        [LEAN, str(ROOT / "prattle" / "CertifiedVM.lean")],
        text=True,
        check=False,
        capture_output=True,
        timeout=30,
    )
    assert cp.returncode == 0, cp.stdout + cp.stderr
    assert all(n in cp.stdout for n in CORE_THEOREMS)


@lean_required
def test_source_contracts_and_vm_public_cli(tmp_path):
    out = tmp_path / "vm"
    path = ROOT / "examples" / "certified_vm.pr"

    def cli(action, *args):
        return subprocess.run(
            [
                sys.executable,
                "-m",
                "prattle.cli",
                action,
                str(path),
                "--lean",
                LEAN,
                *args,
            ],
            text=True,
            check=False,
            capture_output=True,
            timeout=120,
        )

    res = cli("certified-build", "--out", str(out))
    assert res.returncode == 0, res.stderr
    assert "25 kernel-checked theorems" in res.stdout
    res = cli("certified-check", "--build", str(out))
    assert res.returncode == 0, res.stderr
    res = cli(
        "certified-run",
        "--build",
        str(out),
        "--function",
        "double_count",
        "--args",
        "17",
    )
    assert res.returncode == 0, res.stderr
    assert res.stdout.strip() == "37"
    record = json.loads((out / "assurance.json").read_text())
    assert record["format"] == "certified-vm-1"
    assert set(CORE_THEOREMS) <= set(record["theorems"])
    assert "CPython" not in " ".join(record["trusted"])
    assert {x.name for x in out.iterdir()} == {"Program.lean", "assurance.json"}


@lean_required
@pytest.mark.parametrize(
    ("fn", "args", "expected"),
    [
        ("withdraw", [100, 30], 70),
        ("maximum", [-24, -12], -12),
        ("fixed", [-(2**80)], -(2**80) + 6),
        ("count", [0], 0),
    ],
)
def test_execution_samples(tmp_path, fn, args, expected):
    # Single function source to make negative/huge inputs and actual VM
    # execution inexpensive; no Python exec of source in this test.
    import ast

    only = next(n for n in ast.parse(SOURCE).body if n.name == fn)
    source = ast.unparse(only) + "\n"
    out = tmp_path / "vm"
    certified_build(source, out, LEAN)
    assert certified_run(source, out, fn, args, LEAN) == expected


@lean_required
def test_dynamic_signed_range_induction(tmp_path):
    source = src("""
        @requires(n >= 3)
        @ensures(result == n - 3)
        def offset(n: int) -> int:
            total: int = 0
            for i in range(3, n):
                invariant(total == i - 3)
                total += 1
            return total

        @requires(n >= 0)
        @ensures(result == n)
        def reverse(n: int) -> int:
            total: int = 0
            for i in range(n, 0, -1):
                invariant(total == n - i)
                total += 1
            return total
    """)
    out = tmp_path / "vm"
    r = certified_build(source, out, LEAN)
    assert len(r["theorems"]) == 16
    assert certified_run(source, out, "offset", [11], LEAN) == 8
    assert certified_run(source, out, "reverse", [9], LEAN) == 9


@lean_required
def test_invalid_external_input(tmp_path):
    out = tmp_path / "vm"
    certified_build(SIMPLE, out, LEAN)
    with pytest.raises(PrattleError, match="precondition failed"):
        certified_run(SIMPLE, out, "increment", [-1], LEAN)
    with pytest.raises(PrattleError, match="arity"):
        certified_run(SIMPLE, out, "increment", [], LEAN)
    with pytest.raises(PrattleError, match="exact integers"):
        certified_run(SIMPLE, out, "increment", [True], LEAN)
    with pytest.raises(PrattleError, match="unknown certified"):
        certified_run(SIMPLE, out, "missing", [1], LEAN)


@lean_required
@pytest.mark.parametrize(
    "source",
    [
        SIMPLE.replace("return x + 1", "return x + 2"),
        SIMPLE.replace("x >= 0", "x > 0 and x < 0"),
        src("""
        @requires(n >= 0)
        @ensures(result == n)
        def bad(n:int)->int:
            a:int=0
            for i in range(n):
                invariant(a == i + 1)
                a += 1
            return a
    """),
        src("""
        @requires(n >= 0)
        @ensures(result == n)
        def bad(n:int)->int:
            a:int=0
            for i in range(n):
                invariant(a == i)
                a += 2
            return a
    """),
        src("""
        @requires(n >= 0)
        @ensures(result == n + 1)
        def bad(n:int)->int:
            a:int=0
            for i in range(n):
                invariant(a == i)
                a += 1
            return a
    """),
    ],
)
def test_invalid_programs_fail_closed(tmp_path, source):
    out = tmp_path / "bad"
    with pytest.raises(PrattleError):
        certified_build(source, out, LEAN, 30)
    assert not out.exists()


@pytest.mark.parametrize(
    "source",
    [
        SIMPLE.replace("return x + 1", "return x // 1"),
        SIMPLE.replace("return x + 1", "assert False\n    return x + 1"),
        SIMPLE.replace("x: int", "x: u32"),
        SIMPLE.replace("@ensures(result == x + 1)\n", ""),
        src("""
        @ensures(result == x)
        def unsupported(x: int) -> int:
            a: int = x
            for i in range(x):
                a += 1
            return a
    """),
        src("""
        @ensures(result == x)
        def unsupported(x: int) -> int:
            a: int = x
            for i in range(0):
                a = True
            return a
    """),
        src("""
        @ensures(result == x)
        def unsupported(x: int) -> int:
            a: int = x
            for i in range(1000):
                a += 1
            return a
    """),
    ],
)
def test_unsupported_program_no_fallback(tmp_path, source):
    with pytest.raises(PrattleError):
        generate(source)
    assert not (tmp_path / "vm").exists()


@lean_required
def test_check_source_and_artifact_tamper(tmp_path):
    out = tmp_path / "vm"
    record = certified_build(SIMPLE, out, LEAN)
    assert certified_check(SIMPLE, out, LEAN) == record
    with pytest.raises(PrattleError, match="source digest"):
        certified_check(SIMPLE + "\n", out, LEAN)
    artifact = out / "Program.lean"
    original = artifact.read_bytes()
    artifact.write_bytes(original + b"\n-- changed executable\n")
    forged = dict(record)
    forged["program_sha256"] = hashlib.sha256(artifact.read_bytes()).hexdigest()
    (out / "assurance.json").write_text(json.dumps(forged))
    with pytest.raises(PrattleError, match="manifest differs"):
        certified_run(SIMPLE, out, "increment", [1], LEAN)
    artifact.write_bytes(original)
    forged = dict(record)
    forged["format"] = "prattle-vc-2"
    (out / "assurance.json").write_text(json.dumps(forged))
    with pytest.raises(PrattleError, match="not a certified"):
        certified_check(SIMPLE, out, LEAN)


@lean_required
def test_forged_witness_rejected_by_kernel():
    text, _, names = generate(SIMPLE, {"increment": [-1]})
    with pytest.raises(PrattleError, match="rejected"):
        kernel_check(text, names, LEAN, 30)


@lean_required
def test_admitted_or_unexpected_axiom_rejected():
    text, _, names = generate(SIMPLE)
    # Try to introduce proof through a custom axiom with the same goal.
    text = text.replace(
        "theorem prattle_contract0",
        "axiom fakeCorrect (env : Env) (h : eval env pre0 ≠ 0) : eval (update env 1 (eval env body0)) post0 ≠ 0\ntheorem prattle_contract0",
    )
    a = text.index("  first", text.index("theorem prattle_contract0"))
    b = text.index("#print axioms prattle_contract0", a)
    text = text[:a] + "  exact fakeCorrect env h\n" + text[b:]
    with pytest.raises(PrattleError, match="disallowed axiom"):
        kernel_check(text, names, LEAN, 30)
