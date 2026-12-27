"""Regression suite for v0.2 proof, ownership, refinement and loop semantics."""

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
from test_toolchain import load_module, src

from prattle.certificates import replay
from prattle.compiler import sha
from prattle.errors import PrattleError
from prattle.kernel import certify
from prattle.toolchain import build, check_build, verify_source
from prattle.verifier import Obligation, VerificationFailure

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("PRATTLE_LEAN") or shutil.which("lean")
lean_required = pytest.mark.skipif(
    not LEAN, reason="Lean 4.19.0 not installed; set PRATTLE_LEAN"
)


def code(s):
    return textwrap.dedent(s).strip() + "\n"


def compile_module(s, tmp_path, name="build", **kwargs):
    out = tmp_path / name
    build(code(s), out, timeout_ms=10000, **kwargs)
    check_build(code(s), out, timeout_ms=10000, **kwargs)
    return load_module(out / "module.py"), load_module(out / "module.pyc")


def test_extended_examples(tmp_path):
    for name in ("strict_scalar", "owned_list", "loops_collections"):
        source = (ROOT / "examples" / (name + ".pr")).read_text()
        out = tmp_path / name
        build(source, out, timeout_ms=10000)
        check_build(source, out, timeout_ms=10000)
        p = load_module(out / "module.py")
        q = load_module(out / "module.pyc")
        if name == "strict_scalar":
            for m in (p, q):
                assert m.withdraw(100, 30) == 70
                for n in range(25):
                    assert m.count(n) == m.while_count(n) == m.recursive_count(n) == n
                with pytest.raises(ValueError):
                    m.withdraw(2**32, 0)
                with pytest.raises(ValueError):
                    m.withdraw(-1, 0)
                with pytest.raises(TypeError):
                    m.withdraw(True, 0)
                with pytest.raises(ValueError):
                    m.withdraw(1, 2)
        if name == "owned_list":
            for m in (p, q):
                xs = (1, 2, 3)
                assert m.append_copy(xs, 4) == (1, 2, 3, 4)
                assert m.replace_first(xs, 9) == (9, 2, 3)
                assert m.drop_last(xs) == (1, 2)
                assert xs == (1, 2, 3)
        if name == "loops_collections":
            for m in (p, q):
                for xs in [(), (1,), (-4, 0, 7)]:
                    assert m.increment_all(xs) == tuple(x + 1 for x in xs)
                for n in range(15):
                    for limit in range(-3, 18):
                        assert m.stop_at(n, limit) == min(n, max(0, limit))
                for n in range(-40, 40):
                    for d in range(-10, 11):
                        if d:
                            assert m.python_mod(n, d) == n % d
                with pytest.raises(ValueError):
                    m.python_mod(4, 0)


def test_quantified_sequence_verification_independent_of_query_history(tmp_path):
    source = src("loops_collections")
    # Repeat in the same process, interleaving a different quantified program.
    # The original loop and its complete inductive VCs must still verify.
    expected_queries = None
    for run in range(3):
        verify_source(src("search"), timeout_ms=10000)
        out = tmp_path / f"sequence-{run}"
        cert = build(source, out, timeout_ms=10000)
        checked = check_build(source, out, timeout_ms=10000)
        assert replay(cert, "z3", 10000) == len(cert["obligations"])
        queries = [ob["query_sha256"] for ob in cert["obligations"]]
        assert queries == [ob["query_sha256"] for ob in checked["obligations"]]
        if expected_queries is not None:
            assert queries == expected_queries
        expected_queries = queries
        assert any(
            ob["function"] == "increment_all"
            and ob["kind"] == "range invariant preservation"
            and ob["line"] == 7
            and ob["expected"] == ob["result"] == "unsat"
            and "forall" in ob["query"]
            for ob in cert["obligations"]
        )

    # An actual induction failure must be SAT, not accepted or merely timed out.
    mutant = source.replace("out.append(xs[i] + 1)", "out.append(xs[i] + 2)")
    assert mutant != source
    out = tmp_path / "rejected"
    with pytest.raises(VerificationFailure) as exc:
        build(mutant, out, timeout_ms=10000)
    ob = exc.value.obligation
    assert ob.function == "increment_all"
    assert ob.kind == "range invariant preservation"
    assert ob.expected == "unsat" and ob.result == "sat" and ob.model
    assert not out.exists()


def test_signed_division_and_index_exhaustive(tmp_path):
    s = """
    @requires(d != 0)
    @ensures(result == n // d)
    def quotient(n:int,d:int)->int:
        return n // d
    @requires(-len(xs) <= index < len(xs))
    @ensures(result == xs[index])
    def item(xs:tuple[int,...],index:int)->int:
        return xs[index]
    """
    p, q = compile_module(s, tmp_path)
    for n in range(-30, 31):
        for d in range(-12, 13):
            if d:
                assert p.quotient(n, d) == q.quotient(n, d) == n // d
    for xs in [(1,), (3, 5, 7), (0, -1, 0, 3)]:
        for i in range(-len(xs), len(xs)):
            assert p.item(xs, i) == q.item(xs, i) == xs[i]


def test_range_strides_and_frozen_bound(tmp_path):
    s = """
    @requires(n>=0)
    @ensures(2*result>=n and 2*result<n+2)
    def forward(n:int)->int:
        c:int=0
        for i in range(0,n,2):
            invariant(i==2*c)
            c+=1
        return c
    @requires(n>=0)
    @ensures(2*result>=n and 2*result<n+2)
    def backward(n:int)->int:
        c:int=0
        for i in range(n,0,-2):
            invariant(i==n-2*c)
            c+=1
        return c
    @requires(n>=0)
    @ensures(result==n)
    def frozen(n:int)->int:
        stop:int=n
        c:int=0
        for i in range(stop):
            invariant(c==i)
            stop=0
            c+=1
        return c
    def safe_scan(xs:tuple[int,...])->int:
        total:int=0
        for i in range(len(xs)):
            total+=xs[i]
        return total
    """
    p, q = compile_module(s, tmp_path)
    for m in (p, q):
        for n in range(50):
            assert m.forward(n) == len(range(0, n, 2))
            assert m.backward(n) == len(range(n, 0, -2))
            assert m.frozen(n) == n
        assert m.safe_scan((1, 2, 3)) == 6


def test_copy_ownership_and_index_mutation(tmp_path):
    s = """
    @requires(len(xs)>0)
    @ensures(result == xs[-1])
    def snapshot(xs:tuple[int,...])->int:
        first:list[int]=list(xs)
        second:list[int]=list(first)
        first[-1]=first[-1]+1
        return second[-1]
    """
    p, q = compile_module(s, tmp_path)
    for m in (p, q):
        assert m.snapshot((1, 2, 3)) == 3


BAD = [
    (
        "overflow return",
        """
def f(x:u8)->u8:
    return x+1
""",
        "u8 range",
    ),
    (
        "overflow assignment",
        """
def f(x:u8)->int:
    y:u8=x
    y+=1
    return y
""",
        "u8 range",
    ),
    (
        "overflow call",
        """
def g(x:i8)->int:
    return x
def f(x:int)->int:
    return g(x)
""",
        "call g argument",
    ),
    (
        "list alias",
        """
def f(xs:tuple[int,...])->int:
    a:list[int]=list(xs)
    b:list[int]=a
    return len(b)
""",
        "fresh list",
    ),
    (
        "list parameter escapes",
        """
def f(xs:list[int])->int:
    return len(xs)
""",
        "escape",
    ),
    (
        "list return escapes",
        """
def f(x:int)->list[int]:
    a:list[int]=[x]
    return a
""",
        "escape",
    ),
    (
        "pop empty",
        """
def f()->int:
    a:list[int]=[]
    a.pop()
    return 0
""",
        "nonempty",
    ),
    (
        "unsafe mutation",
        """
def f(xs:tuple[int,...])->int:
    a:list[int]=list(xs)
    a[0]=1
    return 0
""",
        "sequence index",
    ),
    (
        "wrong element",
        """
def f()->int:
    a:list[int]=[]
    a.append(True)
    return len(a)
""",
        "expected int",
    ),
    (
        "mutating immutable tuple",
        """
def f(xs:tuple[int,...])->int:
    a:tuple[int,...]=xs
    a[0]=1
    return 0
""",
        "owned local list",
    ),
    (
        "index not writable",
        """
def f(n:int)->int:
    for i in range(n):
        i=1
    return 0
""",
        "immutable",
    ),
    (
        "index not in scope",
        """
def f(n:int)->int:
    for i in range(n):
        pass
    return i
""",
        "undefined",
    ),
    (
        "range zero step",
        """
def f()->int:
    for i in range(1,2,0):
        pass
    return 0
""",
        "nonzero",
    ),
    (
        "range dynamic step",
        """
def f(n:int)->int:
    for i in range(1,2,n):
        pass
    return 0
""",
        "literal",
    ),
    (
        "continue preserves invariant",
        """
@requires(n>=0)
def f(n:int)->int:
    c:int=0
    for i in range(n):
        invariant(c==i)
        continue
    return c
""",
        "range invariant preservation",
    ),
    (
        "break path must satisfy post",
        """
@requires(n>0)
@ensures(result==n)
def f(n:int)->int:
    c:int=0
    for i in range(n):
        invariant(c==i)
        break
    return c
""",
        "ensures",
    ),
    (
        "continue decreases while",
        """
@requires(n>0)
def f(n:int)->int:
    i:int=n
    while i>0:
        invariant(i>=0)
        decreases(i)
        continue
    return i
""",
        "strictly decreases",
    ),
    (
        "recursive nondecreasing",
        """
@requires(n>=0)
@decreases(n)
def f(n:int)->int:
    if n==0:
        return 0
    return f(n)
""",
        "recursive measure strictly decreases",
    ),
    (
        "negative entry measure",
        """
@decreases(n)
def f(n:int)->int:
    if n==0:
        return 0
    return f(n-1)
""",
        "entry measure nonnegative",
    ),
    (
        "recursive call precondition",
        """
@requires(n>=0)
@decreases(n)
def f(n:int)->int:
    if n==0:
        return 0
    return f(n-2)
""",
        "call f: requires",
    ),
]


@pytest.mark.parametrize("name,source,expected", BAD, ids=[p[0] for p in BAD])
def test_new_negative_cases(tmp_path, name, source, expected):
    out = tmp_path / "bad"
    with pytest.raises(PrattleError, match=expected):
        build(code(source), out, timeout_ms=10000)
    assert not out.exists()


@lean_required
def test_strict_kernel_build_check_and_downgrade(tmp_path):
    source = src("strict_scalar")
    out = tmp_path / "strict"
    cert = build(source, out, proof="lean", lean=LEAN, timeout_ms=10000)
    assert cert["proof"]["theorems"] == sum(
        o["expected"] == "unsat" for o in cert["obligations"]
    )
    assert (out / "proofs.lean").is_file()
    check_build(source, out, proof="lean", lean=LEAN, timeout_ms=10000)
    p = out / "proofs.lean"
    p.write_text(p.read_text() + "\n-- altered proof artifact\n")
    c = out / "certificate.json"
    d = json.loads(c.read_text())
    d["artifacts"]["proofs.lean"] = sha(p.read_bytes())
    c.write_text(json.dumps(d))
    with pytest.raises(PrattleError, match="differs from regenerated"):
        check_build(source, out, proof="lean", lean=LEAN, timeout_ms=10000)
    d["proof"] = {"mode": "smt", "theorems": 0}
    del d["artifacts"]["proofs.lean"]
    c.write_text(json.dumps(d))
    with pytest.raises(PrattleError, match="assurance"):
        check_build(source, out, proof="lean", lean=LEAN, timeout_ms=10000)


@lean_required
def test_kernel_rejects_false_solver_verdict():
    q = "(declare-fun x () Int)\n(assert (= x 1))\n(check-sat)\n"
    forged = Obligation(
        "fake",
        "ensures",
        1,
        "unsat",
        "unsat",
        q,
        hashlib.sha256(q.encode()).hexdigest(),
        None,
    )
    with pytest.raises(PrattleError, match="Lean kernel could not check"):
        certify([forged], LEAN)


@lean_required
def test_kernel_boolean_condition(tmp_path):
    s = """
    @ensures(result == (x if flag else -x))
    def flip(flag:bool,x:int)->int:
        return x if flag else -x
    """
    p, q = compile_module(s, tmp_path, proof="lean", lean=LEAN)
    assert p.flip(True, 2) == 2 and q.flip(False, 2) == -2


@lean_required
def test_strict_kernel_unsupported_theory_fails_closed(tmp_path):
    out = tmp_path / "must-not-exist"
    with pytest.raises(PrattleError, match="kernel mode does not support"):
        build(src("owned_list"), out, proof="lean", lean=LEAN, timeout_ms=10000)
    assert not out.exists()


def test_json_diagnostics_cli(tmp_path):
    bad = tmp_path / "bad"
    r = subprocess.run(
        [
            sys.executable,
            "-m",
            "prattle",
            "build",
            str(ROOT / "examples/unsafe.pr"),
            "--out",
            str(bad),
            "--diagnostics-json",
        ],
        cwd=ROOT,
        text=True,
        capture_output=True,
        check=False,
    )
    assert r.returncode == 1 and not bad.exists()
    d = json.loads(r.stderr)
    assert d["status"] == "rejected"
    assert d["obligation"]["kind"] == "ensures" and d["obligation"]["result"] == "sat"
    assert d["obligation"]["model"]
