"""Independent tests of execution, proof failure and source/artifact binding."""

import ast
import hashlib
import json
import os
import shutil
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest

from prattle import rich
from prattle.certified import kernel_check
from prattle.errors import PrattleError

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("PRATTLE_LEAN") or shutil.which("lean")
needs_lean = pytest.mark.skipif(not LEAN, reason="Lean 4.19.0 required")
SIMPLE = "@ensures(result == (x, x + 1))\ndef f(x: int) -> tuple[int, ...]:\n    return (x, x+1)\n"


def source(s):
    return textwrap.dedent(s).strip() + "\n"


@needs_lean
def test_rich_core_no_unproved_axioms():
    text = (ROOT / "prattle" / "RichVM.lean").read_text()
    assert kernel_check(text, rich.CORE, LEAN, 30) == len(rich.CORE)


@needs_lean
def test_rich_cli_roundtrip(tmp_path):
    file = tmp_path / "pair.pr"
    file.write_text(SIMPLE)
    dest = tmp_path / "compiled"

    def cli(action, *args):
        return subprocess.run(
            [
                sys.executable,
                "-m",
                "prattle.cli",
                action,
                str(file),
                "--lean",
                LEAN,
                *args,
            ],
            check=False,
            capture_output=True,
            text=True,
            timeout=180,
        )

    res = cli("rich-build", "--out", str(dest))
    assert res.returncode == 0, res.stderr
    assert "kernel-checked theorems" in res.stdout
    res = cli("rich-check", "--build", str(dest))
    assert res.returncode == 0, res.stderr
    res = cli(
        "rich-run", "--build", str(dest), "--function", "f", "--args-json", "[42]"
    )
    assert res.returncode == 0, res.stderr
    assert json.loads(res.stdout) == [42, 43]


@pytest.fixture(scope="module")
def rich_examples(tmp_path_factory):
    base = tmp_path_factory.mktemp("rich-examples")
    fixtures = {}
    for key in ("rich_vm", "rich_range"):
        s = (ROOT / "examples" / f"{key}.pr").read_text()
        for f in ast.parse(s).body:
            text = ast.unparse(f) + "\n"
            b = base / f.name
            rich.build(text, b, LEAN, 120)
            fixtures[f.name] = (text, b)
    return fixtures


@needs_lean
@pytest.mark.parametrize(
    ("fn", "args", "want"),
    [
        ("first", [[-7, 2]], -7),
        ("make_pair", [2**80], [2**80, 2**80 + 1]),
        ("floor_divide", [7, -3], -3),
        ("increment_byte", [254], 255),
        ("nonnegative_identity", [[0, 7, 9]], [0, 7, 9]),
        ("count", [0], 0),
        ("copy_length", [[-3, 2, 7]], [-3, 2, 7]),
    ],
)
def test_rich_examples_roundtrip(rich_examples, fn, args, want):
    s, b = rich_examples[fn]
    assert rich.run(s, b, fn, args, LEAN, 180) == want


@needs_lean
@pytest.mark.parametrize(
    ("fn", "args"),
    [
        ("first", [[]]),
        ("floor_divide", [1, 0]),
        ("increment_byte", [255]),
        ("increment_byte", [-1]),
        ("nonnegative_identity", [[-1]]),
    ],
)
def test_rich_runtime_precondition_rejected(rich_examples, fn, args):
    s, b = rich_examples[fn]
    with pytest.raises(PrattleError, match="precondition failed"):
        rich.run(s, b, fn, args, LEAN, 180)


@pytest.mark.parametrize("args", [[True], [[]], [], ["1"], [1, 2]])
def test_rich_input_type_and_arity(tmp_path, args):
    # Regenerate an authentic manifest locally without any proof execution;
    # invalid input is rejected up front, before invoking the kernel.
    t, w, n, s = rich.generate(SIMPLE)
    b = tmp_path / "b"
    b.mkdir()
    (b / "Program.lean").write_text(t)
    (b / "assurance.json").write_text(json.dumps(rich.manifest(SIMPLE, t, w, n, s)))
    with pytest.raises(PrattleError, match="integer|arity"):
        rich.run(SIMPLE, b, "f", args, "nonexistent")


@needs_lean
@pytest.mark.parametrize(
    "s",
    [
        SIMPLE.replace("x+1", "x+2"),
        source("""
        @ensures(result == 0)
        def f(x: int) -> int:
            y: int = 1 // x
            return 0
    """),
        source("""
        @ensures(result == 7)
        def f(xs: tuple[int, ...]) -> int:
            y: int = xs[999]
            return 7
    """),
        source("""
        @ensures(result == x + 1)
        def f(x: u8) -> u8:
            return x + 1
    """),
        source("""
        @ensures(result == x)
        def f(x: int) -> int:
            prove(False)
            return x
    """),
        source("""
        @requires(n >= 0)
        @ensures(result == n)
        def count(n: int) -> int:
            a: int = 0
            for i in range(n):
                invariant(a == i)
                a += 2
            return a
    """),
    ],
)
def test_rich_failed_proof_publishes_nothing(tmp_path, s):
    out = tmp_path / "bad"
    with pytest.raises(PrattleError):
        rich.build(s, out, LEAN, 30)
    assert not out.exists()


def test_inconsistent_rich_precondition_rejected():
    s = source("""
        @requires(x > 1)
        @requires(x < 0)
        @ensures(result == x)
        def f(x: int) -> int:
            return x
    """)
    with pytest.raises(PrattleError, match="witness"):
        rich.generate(s)


@needs_lean
def test_false_rich_witness_rejected():
    s = source("""
        @requires(x >= 0)
        @ensures(result == x)
        def f(x: int) -> int:
            return x
    """)
    text, _, names, _ = rich.generate(s, {"f": [-1]})
    with pytest.raises(PrattleError, match="rejected"):
        kernel_check(text, names, LEAN, 30)


def test_rich_artifact_cannot_be_replaced_with_rehashed_code(tmp_path):
    t, w, n, s = rich.generate(SIMPLE)
    b = tmp_path / "vm"
    b.mkdir()
    forged = t + "\n-- modified bytes"
    (b / "Program.lean").write_text(forged)
    record = rich.manifest(SIMPLE, t, w, n, s)
    record["program_sha256"] = hashlib.sha256(forged.encode()).hexdigest()
    (b / "assurance.json").write_text(json.dumps(record))
    with pytest.raises(PrattleError, match="manifest differs"):
        rich.check(SIMPLE, b)
    with pytest.raises(PrattleError, match="source digest"):
        rich.check(SIMPLE + "\n", b)


@pytest.mark.parametrize(
    "s",
    [
        source("""
        @ensures(result == n)
        @decreases(n)
        def f(n: int) -> int:
            return f(n-1)
    """),
        source("""
        @ensures(result == 1)
        def f(xs: tuple[int, ...]) -> int:
            a: list[int] = list(xs)
            b: list[int] = a
            return 1
    """),
        source("""
        @ensures(result == n)
        def f(n: int) -> int:
            a: int = 0
            while a < n:
                invariant(a >= 0)
                decreases(n-a)
                a += 1
            return a
    """),
        source("""
        @ensures(result == 0)
        def f(xs: tuple[int, ...]) -> int:
            xs[0] = 1
            return 0
    """),
    ],
)
def test_unsupported_rich_constructs_fail_closed(s):
    with pytest.raises(PrattleError):
        rich.generate(s)


@needs_lean
def test_rich_calls_and_pop_and_modulo(tmp_path):
    s = (ROOT / "examples" / "rich_functions.pr").read_text()
    out = tmp_path / "vm"
    record = rich.build(s, out, LEAN, 120)
    assert len(record["theorems"]) == len(rich.CORE) + 12
    assert rich.run(s, out, "twice", [10], LEAN, 120) == 12
    assert rich.run(s, out, "remainder", [7, -3], LEAN, 120) == 7 % -3
    assert rich.run(s, out, "pop_last", [[1, 2, 3]], LEAN, 120) == [1, 2]
