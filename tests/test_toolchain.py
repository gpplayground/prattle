import importlib.machinery
import importlib.util
import json
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest

from prattle.certificates import load, replay
from prattle.compiler import sha
from prattle.errors import PrattleError
from prattle.toolchain import build, check_build, verify_source

ROOT = Path(__file__).resolve().parents[1]


def src(name):
    return (ROOT / "examples" / (name + ".pr")).read_text()


def code(s):
    return textwrap.dedent(s).strip() + "\n"


def load_module(path):
    if path.suffix == ".pyc":
        loader = importlib.machinery.SourcelessFileLoader("test_artifact", str(path))
        spec = importlib.util.spec_from_loader("test_artifact", loader)
    else:
        spec = importlib.util.spec_from_file_location("test_artifact", path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


@pytest.mark.parametrize("name", ["arithmetic", "bank", "search"])
def test_compile_check_replay_in_same_process(tmp_path, name):
    source = src(name)
    out = tmp_path / "result"
    record = build(source, out, timeout_ms=10000)
    assert record["obligations"]
    regenerated = check_build(source, out, timeout_ms=10000)
    assert len(record["obligations"]) == len(regenerated["obligations"])
    assert replay(load(out / "certificate.json"), "z3", 10000) == len(
        record["obligations"]
    )
    py = load_module(out / "module.py")
    pyc = load_module(out / "module.pyc")
    if name == "arithmetic":
        for n in range(50):
            assert py.triangular(n) == pyc.triangular(n) == n * (n + 1) // 2
        for n in range(-20, 20):
            for d in range(1, 10):
                assert py.remainder(n, d) == pyc.remainder(n, d) == n % d
        for x in range(-10, 10):
            assert py.nonnegative(x) == pyc.nonnegative(x) == abs(x)
        with pytest.raises(ValueError):
            py.triangular(-1)
        with pytest.raises(TypeError):
            py.triangular(True)  # Python bool is not Prattle int
    if name == "bank":
        for s in range(12):
            for r in range(9):
                for t in range(s + 1):
                    assert (
                        py.transfer(s, r, t) == pyc.transfer(s, r, t) == (s - t, r + t)
                    )
        with pytest.raises(ValueError):
            py.transfer(1, 2, 3)
    if name == "search":
        for xs in [(), (0,), (1, 2, 1), (2, -1, 2, 2), (9, 8, 7, 0)]:
            for target in range(-1, 10):
                exp = xs.index(target) if target in xs else -1
                assert py.first_index(xs, target) == pyc.first_index(xs, target) == exp
        for xs in [(), (0,), (1, 2, 0)]:
            for i in range(-3, 5):
                expected = xs[i] if 0 <= i < len(xs) else 0
                assert py.at_or_zero(xs, i) == pyc.at_or_zero(xs, i) == expected
        with pytest.raises(ValueError):
            py.at_or_zero((-1,), 0)
        with pytest.raises(TypeError):
            py.first_index([1, 2], 1)
        with pytest.raises(TypeError):
            py.first_index((True,), 1)


@pytest.mark.parametrize(
    "mutant_body",
    [
        "    return 0\n",
        "    if 0 <= i < len(xs):\n        return xs[i]\n    return 1\n",
    ],
    ids=["constant-zero", "wrong-fallback"],
)
def test_search_postconditions_catch_body_mutants(tmp_path, mutant_body):
    source = src("search")
    signature = "def at_or_zero(xs: tuple[int, ...], i: int) -> int:\n"
    prefix, separator, body = source.partition(signature)
    assert (
        separator
        and body == "    if 0 <= i < len(xs):\n        return xs[i]\n    return 0\n"
    )
    mutant = tmp_path / "mutant.pr"
    mutant.write_text(prefix + separator + mutant_body)
    out = tmp_path / "must-not-exist"
    # Use a separate verifier process so adversarial queries cannot perturb
    # solver state in other tests (notably quantified sequence obligations).
    result = subprocess.run(
        [
            sys.executable,
            "-m",
            "prattle",
            "build",
            str(mutant),
            "--out",
            str(out),
            "--timeout-ms",
            "10000",
            "--diagnostics-json",
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 1, result.stderr
    diagnostic = json.loads(result.stderr)
    assert diagnostic["status"] == "rejected"
    obligation = diagnostic["obligation"]
    assert obligation["function"] == "at_or_zero"
    assert obligation["kind"] == "ensures"
    assert obligation["expected"] == "unsat"
    assert obligation["result"] == "sat"
    assert obligation["model"]
    assert not out.exists()


@pytest.mark.parametrize("name", ["bank", "arithmetic"])
def test_crosscheck_cvc5(tmp_path, name):
    out = tmp_path / "dual"
    cert = build(src(name), out, crosscheck=True, timeout_ms=10000)
    assert replay(cert, "cvc5", 10000) == len(cert["obligations"])
    check_build(src(name), out, crosscheck=True, timeout_ms=10000)


BAD_PROGRAMS = [
    (
        "wrong postcondition",
        """
@ensures(result >= 0)
def wrong(x: int) -> int:
    return x - 1
""",
        "ensures",
    ),
    (
        "missing call precondition",
        """
@requires(x > 0)
@ensures(result == x)
def positive(x: int) -> int:
    return x
def call(x: int) -> int:
    return positive(x)
""",
        "call positive: requires",
    ),
    (
        "division",
        """
def divide(x: int, y: int) -> int:
    return x // y
""",
        "nonzero divisor",
    ),
    (
        "zero literal divisor",
        """
def divide(x: int) -> int:
    return x // 0
""",
        "nonzero divisor",
    ),
    (
        "index",
        """
def item(xs: tuple[int, ...]) -> int:
    return xs[0]
""",
        "sequence index",
    ),
    (
        "negative out-of-bounds index",
        """
@requires(len(xs)>0)
def item(xs: tuple[int, ...]) -> int:
    return xs[-len(xs)-1]
""",
        "sequence index",
    ),
    (
        "loop missing invariant",
        """
def loop(n: int) -> int:
    i: int = 0
    while i < n:
        decreases(n-i)
        i += 1
    return i
""",
        "invariant",
    ),
    (
        "loop initiation",
        """
def loop(n: int) -> int:
    i: int = 0
    while i < n:
        invariant(i>0)
        decreases(n-i)
        i += 1
    return i
""",
        "initiation",
    ),
    (
        "loop preservation",
        """
def loop(n: int) -> int:
    i: int = 0
    while i < n:
        invariant(i>=0)
        decreases(n-i)
        i -= 1
    return i
""",
        "preservation",
    ),
    (
        "termination",
        """
@requires(n>0)
def stuck(n: int) -> int:
    i: int = n
    while i>0:
        invariant(i>=0)
        decreases(i)
        i += 1
    return i
""",
        "strictly decreases",
    ),
    (
        "vacuous",
        """
@requires(x>0)
@requires(x<0)
def inconsistent(x: int) -> int:
    return x
""",
        "consistency",
    ),
    (
        "recursive",
        """
def f(x: int) -> int:
    return f(x)
""",
        "recursive",
    ),
    (
        "mutual recursion",
        """
def f(x: int) -> int:
    return g(x)
def g(x: int) -> int:
    return f(x)
""",
        "recursive",
    ),
    (
        "wrong type",
        """
def f(x: int) -> int:
    return True
""",
        "expected int",
    ),
    (
        "truthy",
        """
def f(x: int) -> int:
    if x:
        return 1
    return 0
""",
        "expected bool",
    ),
    (
        "implicit fallthrough",
        """
def f(x: int) -> int:
    if x>0:
        return 1
""",
        "fallthrough",
    ),
    (
        "uninitialized local",
        """
def f(x: int) -> int:
    v: int = v
    return v
""",
        "uninitialized",
    ),
    (
        "mutable input",
        """
def f(x: int) -> int:
    x = 5
    return x
""",
        "immutable",
    ),
    (
        "unsupported dynamic code",
        """
def f(x: int) -> int:
    return eval(x)
""",
        "unknown function",
    ),
    (
        "import",
        """
import os
def f(x: int) -> int:
    return x
""",
        "top-level",
    ),
    (
        "mutation",
        """
def f(xs: tuple[int, ...]) -> int:
    xs[0] = 1
    return 1
""",
        "assignment target",
    ),
    (
        "unchecked assume",
        """
def f(x: int) -> int:
    assume(x>0)
    return x
""",
        "unsupported statement",
    ),
    (
        "wrong proof hint",
        """
def f(x: int) -> int:
    prove(x>0)
    return x
""",
        "assert/prove",
    ),
    (
        "unsafe contract",
        """
@requires(xs[0]>0)
def f(xs: tuple[int, ...]) -> int:
    return 1
""",
        "sequence index",
    ),
    (
        "reserved builtin",
        """
def len(x: int) -> int:
    return x
""",
        "reserved",
    ),
    (
        "post references local",
        """
@ensures(result==y)
def f(x: int) -> int:
    y: int = 1
    return y
""",
        "undefined",
    ),
]


@pytest.mark.parametrize(
    "name,source,expected", BAD_PROGRAMS, ids=[p[0] for p in BAD_PROGRAMS]
)
def test_rejects_bad_program(tmp_path, name, source, expected):
    out = tmp_path / "must-not-exist"
    with pytest.raises(PrattleError, match=expected):
        build(code(source), out, timeout_ms=10000)
    assert not out.exists()


def test_short_circuit_and_conditional(tmp_path):
    source = code("""
    @requires(d>0)
    @ensures(result==x//d)
    def safe_div(x: int,d: int) -> int:
        return x//d
    @ensures(result>=0)
    def example(x: int, d: int) -> int:
        if d>0 and safe_div(x,d)>0:
            return safe_div(x,d)
        return 0
    @ensures(result>=0)
    def at_zero_or_pos(xs: tuple[int,...]) -> int:
        return abs(xs[0]) if len(xs)>0 else 0
    """)
    out = tmp_path / "guarded"
    build(source, out)
    m = load_module(out / "module.py")
    assert m.example(5, 0) == 0
    assert m.example(5, 2) == 2
    assert m.at_zero_or_pos(()) == 0
    assert m.at_zero_or_pos((-5,)) == 5


def test_tuple_concat_nested_loop_and_proof_erasure(tmp_path):
    source = code("""
    @ensures(result==n)
    @requires(n>=0)
    def invalid_order(n:int)->int:
        return n
    """)
    with pytest.raises(PrattleError, match="requires must precede"):
        verify_source(source)
    source = code("""
    @requires(n>=0)
    @ensures(result==n)
    def nest(n:int)->int:
        i:int=0
        j:int=0
        while i<n:
            invariant(0<=i<=n)
            decreases(n-i)
            j=0
            while j<2:
                invariant(0<=j<=2)
                decreases(2-j)
                j+=1
            prove(j==2)
            i+=1
        assert i==n
        return i
    @ensures(len(result)==len(a)+1)
    def append(a:tuple[int,...],x:int)->tuple[int,...]:
        return a+(x,)
    """)
    out = tmp_path / "proof"
    build(source, out)
    p = (out / "module.py").read_text()
    assert "invariant(" not in p and "decreases(" not in p and "prove(" not in p
    m = load_module(out / "module.py")
    assert m.nest(7) == 7
    assert m.append((1, 2), 3) == (1, 2, 3)


def test_tampering_even_with_changed_artifact_hash(tmp_path):
    source = src("bank")
    out = tmp_path / "tamper"
    build(source, out)
    p = out / "module.py"
    cert_path = out / "certificate.json"
    data = json.loads(cert_path.read_text())
    p.write_text(p.read_text().replace("balance - amount", "balance + amount"))
    data["artifacts"]["module.py"] = sha(p.read_bytes())
    cert_path.write_text(json.dumps(data))
    with pytest.raises(PrattleError, match="changed executable statement"):
        check_build(source, out)


def test_tampered_certificate_and_source(tmp_path):
    source = src("bank")
    out = tmp_path / "cert"
    build(source, out)
    with pytest.raises(PrattleError, match="source digest"):
        check_build(source + "\n# changed", out)
    path = out / "certificate.json"
    data = json.loads(path.read_text())
    data["obligations"].pop()
    path.write_text(json.dumps(data))
    with pytest.raises(PrattleError, match="differs"):
        check_build(source, out)


def test_bytecode_tampering(tmp_path):
    source = src("bank")
    out = tmp_path / "pyc"
    build(source, out)
    p = out / "module.pyc"
    p.write_bytes(p.read_bytes() + b"junk")
    path = out / "certificate.json"
    data = json.loads(path.read_text())
    data["artifacts"]["module.pyc"] = sha(p.read_bytes())
    path.write_text(json.dumps(data))
    with pytest.raises(PrattleError, match="CPython artifact differs"):
        check_build(source, out)


def test_cli_separate_process_nonzero(tmp_path):
    def run(*args):
        return subprocess.run(
            [sys.executable, "-m", "prattle", *map(str, args)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )

    o = tmp_path / "build"
    r = run(
        "build",
        ROOT / "examples/bank.pr",
        "--out",
        o,
        "--crosscheck",
        "--timeout-ms",
        10000,
    )
    assert r.returncode == 0, r.stderr
    r = run(
        "check",
        ROOT / "examples/bank.pr",
        "--build",
        o,
        "--crosscheck",
        "--timeout-ms",
        10000,
    )
    assert r.returncode == 0, r.stderr
    bad = tmp_path / "bad"
    r = run("build", ROOT / "examples/unsafe.pr", "--out", bad)
    assert r.returncode != 0 and "Counterexample" in r.stderr and not bad.exists()
    r = run("build", ROOT / "examples/bank.pr", "--out", o)
    assert r.returncode != 0 and "already exists" in r.stderr


def test_unknown_solver_fails_closed(tmp_path, monkeypatch):
    import z3

    monkeypatch.setattr(z3.Solver, "check", lambda self: z3.unknown)
    monkeypatch.setattr(z3.Solver, "reason_unknown", lambda self: "simulated timeout")
    out = tmp_path / "unknown"
    with pytest.raises(PrattleError, match="unknown"):
        build(src("bank"), out)
    assert not out.exists()
