"""Source-bound, Lean-checked scalar execution via the formally verified stack VM.

The frontend and orchestration are trusted; the VM compiler is proved in Lean.
The solver is only a candidate generator for precondition witnesses.
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass, field
from importlib.resources import files
from pathlib import Path

import z3

from .errors import PrattleError, require
from .frontend import BOOL, INT, loop_parts, parse

MODE = "certified-vm-1"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
CORE_THEOREMS = {
    "PrattleVM.foldOption_correct",
    "PrattleVM.fold_invariant",
    "PrattleVM.compile_correct",
    "PrattleVM.run_correct",
}
MAX_TERMS = 12000
MAX_STATIC_RANGE = 64


@dataclass(frozen=True)
class Term:
    kind: str
    args: tuple
    ty: str = INT


def lit(value, ty=INT):
    return Term("lit", (int(value),), ty)


def var(index, ty=INT):
    return Term("var", (index,), ty)


def binary(op, a, b, ty=INT):
    return Term("bin", (op, a, b), ty)


def ite(c, a, b, node=None):
    require(c.ty == BOOL and a.ty == b.ty, "certified conditional type mismatch", node)
    return Term("ite", (c, a, b), a.ty)


def neg(a, node=None):
    require(a.ty == BOOL, "certified not requires Boolean", node)
    return ite(a, lit(0, BOOL), lit(1, BOOL))


def combine(items):
    if not items:
        return lit(1, BOOL)
    require(
        all(a.ty == BOOL for a in items), "certified contract/invariant must be Boolean"
    )
    result = items[-1]
    for a in reversed(items[:-1]):
        result = ite(a, result, lit(0, BOOL))
    return result


def arithmetic(op, a, b, node):
    ops = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul"}
    require(type(op) in ops, "certified VM supports +, -, * only", node)
    require(a.ty == b.ty == INT, "certified arithmetic requires integers", node)
    return binary(ops[type(op)], a, b)


def compare(op, a, b, node):
    if isinstance(op, (ast.Eq, ast.NotEq)):
        require(a.ty == b.ty, "certified equality requires matching types", node)
        t = binary("eq", a, b, BOOL)
        return neg(t) if isinstance(op, ast.NotEq) else t
    require(a.ty == b.ty == INT, "certified ordering requires integers", node)
    if isinstance(op, ast.Gt):
        a, b, op = b, a, ast.Lt()
    elif isinstance(op, ast.GtE):
        a, b, op = b, a, ast.LtE()
    require(isinstance(op, (ast.Lt, ast.LtE)), "unsupported comparison", node)
    return binary("lt" if isinstance(op, ast.Lt) else "le", a, b, BOOL)


def expr(node, env, old=None):
    if isinstance(node, ast.Constant):
        require(type(node.value) in (int, bool), "unsupported certified literal", node)
        return lit(node.value, BOOL if type(node.value) is bool else INT)
    if isinstance(node, ast.Name):
        require(node.id in env, f"unbound certified name {node.id!r}", node)
        return env[node.id]
    if isinstance(node, ast.UnaryOp):
        t = expr(node.operand, env, old)
        if isinstance(node.op, ast.Not):
            return neg(t, node)
        require(t.ty == INT, "certified sign requires integer", node)
        if isinstance(node.op, ast.UAdd):
            return t
        require(isinstance(node.op, ast.USub), "unsupported certified unary op", node)
        return binary("sub", lit(0), t)
    if isinstance(node, ast.BinOp):
        return arithmetic(
            node.op, expr(node.left, env, old), expr(node.right, env, old), node
        )
    if isinstance(node, ast.BoolOp):
        values = [expr(x, env, old) for x in node.values]
        require(
            all(t.ty == BOOL for t in values),
            "certified logical operands must be Boolean",
            node,
        )
        if isinstance(node.op, ast.And):
            return combine(values)
        require(isinstance(node.op, ast.Or), "unsupported certified logical op", node)
        result = values[-1]
        for t in reversed(values[:-1]):
            result = ite(t, lit(1, BOOL), result)
        return result
    if isinstance(node, ast.Compare):
        values = [expr(x, env, old) for x in [node.left, *node.comparators]]
        return combine(
            [compare(o, a, b, node) for o, a, b in zip(node.ops, values, values[1:])]
        )
    if isinstance(node, ast.IfExp):
        return ite(
            expr(node.test, env, old),
            expr(node.body, env, old),
            expr(node.orelse, env, old),
            node,
        )
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        name = node.func.id
        if name == "old":
            require(
                old is not None
                and len(node.args) == 1
                and isinstance(node.args[0], ast.Name),
                "invalid old()",
                node,
            )
            require(node.args[0].id in old, "old() requires entry parameter", node)
            return old[node.args[0].id]
        if name in ("abs", "min", "max"):
            a = [expr(x, env, old) for x in node.args]
            require(
                len(a) == (1 if name == "abs" else 2) and all(x.ty == INT for x in a),
                "invalid certified builtin",
                node,
            )
            if name == "abs":
                return ite(
                    binary("lt", a[0], lit(0), BOOL), binary("sub", lit(0), a[0]), a[0]
                )
            c = binary("le", a[0], a[1], BOOL)
            return ite(c, a[0], a[1]) if name == "min" else ite(c, a[1], a[0])
    raise PrattleError(
        f"line {getattr(node, 'lineno', '?')}: certified VM does not support {type(node).__name__}"
    )


def integer_literal(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        v = integer_literal(node.operand)
        if v is not None:
            return -v if isinstance(node.op, ast.USub) else v
    return None


@dataclass
class Loop:
    count: Term
    initial: Term
    index: int
    acc: int
    step: Term
    invariant: Term
    folded: Term


@dataclass
class Scalar:
    name: str
    params: list[str]
    pre: Term
    post: Term
    body: Term
    result_index: int
    loop: Loop | None = None
    witness: list[int] = field(default_factory=list)


class Lowerer:
    def __init__(self, func):
        self.f = func
        self.params = {p: var(i) for i, p in enumerate(func.params)}
        self.result_index = len(self.params)
        self.loop = None
        self.steps = 0

    def supported(self):
        f = self.f
        require(
            all(t == INT for t in f.params.values())
            and f.ret == INT
            and all(t in (INT, BOOL) for t in f.locals.values()),
            "certified VM requires int parameters/result and int/bool locals",
            f.node,
        )
        require(
            not f.calls and f.decrease is None,
            "certified VM excludes user calls and recursion",
            f.node,
        )
        require(f.ensures, "certified mode requires at least one postcondition", f.node)
        # Inspect every statement, including unreachable statements. No silently
        # erased assertions, arbitrary calls, or unsupported control transfer.
        valid_invariants = set()
        for loop in (x for x in ast.walk(f.node) if isinstance(x, ast.For)):
            for st in loop.body:
                if (
                    isinstance(st, ast.Expr)
                    and isinstance(st.value, ast.Call)
                    and isinstance(st.value.func, ast.Name)
                    and st.value.func.id == "invariant"
                ):
                    valid_invariants.add(st)
                else:
                    break
        for s in ast.walk(f.node):
            if isinstance(s, ast.stmt) and s is not f.node:
                require(
                    isinstance(
                        s,
                        (
                            ast.AnnAssign,
                            ast.Assign,
                            ast.AugAssign,
                            ast.If,
                            ast.For,
                            ast.Return,
                            ast.Pass,
                            ast.Expr,
                        ),
                    ),
                    "unsupported certified statement",
                    s,
                )
                if isinstance(s, ast.Expr):
                    require(
                        s in valid_invariants,
                        "certified mode excludes standalone proof and mutation statements",
                        s,
                    )
            if isinstance(s, (ast.BinOp, ast.AugAssign)):
                require(
                    isinstance(s.op, (ast.Add, ast.Sub, ast.Mult)),
                    "certified VM excludes division and modulo",
                    s,
                )
            if isinstance(s, ast.Call):
                require(
                    isinstance(s.func, ast.Name)
                    and s.func.id
                    in {
                        "requires",
                        "ensures",
                        "invariant",
                        "range",
                        "old",
                        "abs",
                        "min",
                        "max",
                    },
                    "unsupported certified call",
                    s,
                )
            if isinstance(s, (ast.Subscript, ast.Tuple, ast.List)):
                require(False, "certified VM excludes sequences", s)

    def assign(self, stmt, env):
        f = self.f
        if isinstance(stmt, ast.AnnAssign):
            name = stmt.target.id
            v = expr(stmt.value, env)
        elif isinstance(stmt, ast.Assign):
            require(
                isinstance(stmt.targets[0], ast.Name),
                "certified assignment requires local",
                stmt,
            )
            name = stmt.targets[0].id
            require(name in env, "certified assignment to unavailable local", stmt)
            v = expr(stmt.value, env)
        elif isinstance(stmt, ast.AugAssign):
            name = stmt.target.id
            require(name in env, "certified update to unavailable local", stmt)
            v = arithmetic(stmt.op, env[name], expr(stmt.value, env), stmt)
        elif isinstance(stmt, ast.Pass):
            return
        else:
            raise PrattleError(
                f"line {stmt.lineno}: certified loop body supports local assignment/pass only"
            )
        require(
            name in f.locals and f.locals[name] == v.ty,
            "certified assignment type mismatch",
            stmt,
        )
        env[name] = v

    def for_loop(self, s, env):
        inv, _, body = loop_parts(s)
        args = s.iter.args
        start, stop, stride = (
            (lit(0), expr(args[0], env), 1)
            if len(args) == 1
            else (
                expr(args[0], env),
                expr(args[1], env),
                integer_literal(args[2]) if len(args) == 3 else 1,
            )
        )
        require(
            start.ty == stop.ty == INT and type(stride) is int and stride != 0,
            "invalid certified range",
            s,
        )
        literals = [integer_literal(a) for a in args]
        if not inv and all(v is not None for v in literals):
            r = range(*literals)
            # Avoid overflowing len(range(...)) on gigantic literal bounds.
            try:
                n = len(r)
            except OverflowError:
                n = MAX_STATIC_RANGE + 1
            require(
                n <= MAX_STATIC_RANGE, "certified literal loop exceeds 64 iterations", s
            )
            # No ghost statements erased; fixed range lowering is trusted frontend.
            for st in body:
                require(
                    isinstance(st, (ast.Assign, ast.AugAssign, ast.Pass)),
                    "certified loop body must be simple assignments/pass",
                    st,
                )
            # Type-check the body even for an empty static range.
            probe = dict(env)
            probe[s.target.id] = lit(r.start)
            for st in body:
                self.assign(st, probe)
            for i in r:
                env[s.target.id] = lit(i)
                for st in body:
                    self.assign(st, env)
            env.pop(s.target.id, None)
            return
        require(
            s in self.f.node.body and self.loop is None,
            "one top-level invariant-bearing VM loop per function",
            s,
        )
        require(
            stride in (-1, 1) and inv,
            "dynamic certified range needs stride ±1 and invariant(s)",
            s,
        )
        modified = set()
        for st in body:
            if isinstance(st, ast.Pass):
                continue
            require(
                isinstance(st, (ast.Assign, ast.AugAssign)),
                "certified dynamic loop body requires simple local assignments",
                st,
            )
            target = st.targets[0] if isinstance(st, ast.Assign) else st.target
            require(
                isinstance(target, ast.Name),
                "certified dynamic loop target must be local",
                st,
            )
            modified.add(target.id)
        require(
            len(modified) == 1,
            "certified dynamic loop requires exactly one accumulator",
            s,
        )
        name = next(iter(modified))
        require(
            name in env and env[name].ty == INT,
            "certified loop accumulator must be initialized int",
            s,
        )
        idx, acc = self.result_index + 1, self.result_index + 2
        count = (
            binary("sub", stop, start) if stride == 1 else binary("sub", start, stop)
        )
        initial = env[name]
        at_head = dict(env)
        at_head[name] = var(acc)
        at_head[s.target.id] = binary("add" if stride == 1 else "sub", start, var(idx))
        invariant = combine([expr(e, at_head) for e in inv])
        work = dict(at_head)
        for st in body:
            self.assign(st, work)
        step = work[name]
        folded = Term("fold", (count, initial, idx, acc, step))
        self.loop = Loop(count, initial, idx, acc, step, invariant, folded)
        env[name] = folded

    def block(self, stmts, env):
        # Iterate linear statements; recurse only at conditionals, with budget.
        env = dict(env)
        for i, s in enumerate(stmts):
            self.steps += 1
            require(
                self.steps <= 1024, "certified control-flow expansion exceeds limit", s
            )
            if isinstance(s, ast.Return):
                value = expr(s.value, env)
                require(value.ty == INT, "certified function must return int", s)
                return value
            if isinstance(s, ast.If):
                c = expr(s.test, env)
                rest = stmts[i + 1 :]
                return ite(
                    c,
                    self.block(s.body + rest, env),
                    self.block(s.orelse + rest, env),
                    s,
                )
            if isinstance(s, ast.For):
                self.for_loop(s, env)
            else:
                self.assign(s, env)
        raise PrattleError("certified function has a path without a return")

    def lower(self):
        self.supported()
        f = self.f
        pre = combine([expr(e, self.params) for e in f.requires])
        post = combine(
            [
                expr(e, {**self.params, "result": var(self.result_index)}, self.params)
                for e in f.ensures
            ]
        )
        body = self.block(f.node.body, self.params)
        return Scalar(
            f.node.name,
            list(self.params),
            pre,
            post,
            body,
            self.result_index,
            self.loop,
        )


def render(term):
    budget = MAX_TERMS

    def visit(t):
        nonlocal budget
        budget -= 1
        require(budget >= 0, "certified IR expression expansion exceeds limit")
        if t.kind in ("lit", "var"):
            return f"(.{t.kind} ({t.args[0]}))"
        if t.kind == "bin":
            op, a, b = t.args
            return f"(.bin .{op} {visit(a)} {visit(b)})"
        if t.kind == "ite":
            return "(.ite " + " ".join(visit(a) for a in t.args) + ")"
        if t.kind == "fold":
            count, init, idx, acc, step = t.args
            return f"(.fold {visit(count)} {visit(init)} {idx} {acc} {visit(step)})"
        raise PrattleError("invalid IR")

    return visit(term)


def find_witness(f):
    """Untrusted candidate finder; Lean subsequently proves the exact witness."""
    variables = [z3.Int(f"x{i}") for i in range(len(f.params))]

    def translate(t):
        if t.kind == "lit":
            return z3.IntVal(t.args[0])
        if t.kind == "var":
            return variables[t.args[0]]
        if t.kind == "ite":
            c, a, b = map(translate, t.args)
            return z3.If(c != 0, a, b)
        if t.kind == "bin":
            op, a, b = t.args
            a, b = translate(a), translate(b)
            if op == "add":
                return a + b
            if op == "sub":
                return a - b
            if op == "mul":
                return a * b
            test = {"eq": a == b, "le": a <= b, "lt": a < b}[op]
            return z3.If(test, 1, 0)
        raise PrattleError("unsupported witness expression")

    solver = z3.Solver()
    solver.set(timeout=3000)
    solver.add(translate(f.pre) != 0)
    require(
        solver.check() == z3.sat, f"cannot find a precondition witness for {f.name}"
    )
    model = solver.model()
    return [model.eval(v, model_completion=True).as_long() for v in variables]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def generate(source, witnesses=None):
    funcs = [Lowerer(f).lower() for f in parse(source).functions.values()]
    if witnesses is not None:
        require(
            set(witnesses) == {f.name for f in funcs}, "certified witness names differ"
        )
    core = files("prattle").joinpath("CertifiedVM.lean").read_text(encoding="utf-8")
    out = [core, "open PrattleVM", ""]
    names = CORE_THEOREMS.copy()

    def decl(name, term):
        out.append(f"def {name} : Expr := {render(term)}")

    def theorem(name, statement, proof):
        out.extend(
            [f"theorem {name} {statement} := by", *proof, f"#print axioms {name}", ""]
        )
        names.add(name)

    def tactic(defs):
        d = ", ".join([*defs, "eval", "applyOp", "update"])
        return [
            "  first",
            f"  | (simp_all [{d}]; done)",
            f"  | (simp_all [{d}] <;> omega; done)",
            f"  | (simp_all [{d}] <;> grind; done)",
            f"  | (simp_all [{d}] <;> split <;> omega; done)",
        ]

    witness_map = {}
    for i, f in enumerate(funcs):
        # Render size bounds before calling the solver.
        decl(f"pre{i}", f.pre)
        decl(f"post{i}", f.post)
        decl(f"body{i}", f.body)
        w = find_witness(f) if witnesses is None else witnesses[f.name]
        require(
            isinstance(w, list)
            and len(w) == len(f.params)
            and all(type(x) is int for x in w),
            "invalid certified witness",
        )
        witness_map[f.name] = w
        witness = "[" + ", ".join(f"({x})" for x in w) + "]"
        theorem(
            f"prattle_witness{i}",
            f": eval (fromArgs {witness}) pre{i} ≠ 0",
            ["  decide"],
        )

        defs = [f"pre{i}", f"post{i}", f"body{i}"]
        facts = []
        if f.loop is not None:
            lp = f.loop
            c, v, step, inv, folded = [
                f"{s}{i}" for s in ("count", "initial", "step", "inv", "loop")
            ]
            for name, term in [
                (c, lp.count),
                (v, lp.initial),
                (step, lp.step),
                (inv, lp.invariant),
                (folded, lp.folded),
            ]:
                decl(name, term)
            defs += [c, v, step, inv, folded]
            index, acc = lp.index, lp.acc
            head = f"update (update env {index} (Int.ofNat j)) {acc} a"
            next_acc = f"eval ({head}) {step}"
            theorem(
                f"prattle_init{i}",
                f"(env : Env) (h : eval env pre{i} ≠ 0) : eval (update (update env {index} 0) {acc} (eval env {v})) {inv} ≠ 0",
                tactic(defs),
            )
            theorem(
                f"prattle_step{i}",
                f"(env : Env) (h : eval env pre{i} ≠ 0) (j : Nat) (a : Int) (hj : j < (eval env {c}).toNat) (hinv : eval ({head}) {inv} ≠ 0) : eval (update (update env {index} (Int.ofNat (j+1))) {acc} ({next_acc})) {inv} ≠ 0",
                tactic(defs),
            )
            theorem(
                f"prattle_loop{i}",
                f"(env : Env) (h : eval env pre{i} ≠ 0) : eval (update (update env {index} (Int.ofNat (eval env {c}).toNat)) {acc} (eval env {folded})) {inv} ≠ 0",
                [
                    f"  unfold {folded}",
                    "  simp only [eval]",
                    f"  exact fold_invariant _ _ _ (fun j a => eval ({head}) {inv} ≠ 0) (prattle_init{i} env h) (prattle_step{i} env h)",
                ],
            )
            facts = [f"  have hloop := prattle_loop{i} env h"]
        theorem(
            f"prattle_contract{i}",
            f"(env : Env) (h : eval env pre{i} ≠ 0) : eval (update env {f.result_index} (eval env body{i})) post{i} ≠ 0",
            [*facts, *tactic(defs)],
        )
        theorem(
            f"prattle_execution{i}",
            f"(env : Env) (h : eval env pre{i} ≠ 0) : ∃ v, run env body{i} = some v ∧ eval (update env {f.result_index} v) post{i} ≠ 0",
            [
                f"  exact ⟨eval env body{i}, run_correct env body{i}, prattle_contract{i} env h⟩"
            ],
        )

    # This is the actual execution entry point. It uses Lean's VM, not CPython
    # evaluation of source or a separately handwritten implementation of code.
    out.extend(
        [
            "def main (args : List String) : IO UInt32 := do",
            "  match args with",
            '  | [] => IO.eprintln "function name required"; return 2',
            "  | fn :: rest =>",
            "    match rest.mapM String.toInt? with",
            '    | none => IO.eprintln "arguments must be integers"; return 2',
            "    | some values =>",
        ]
    )
    for i, f in enumerate(funcs):
        out.extend(
            [
                f'      if fn == "{f.name}" then',
                f'        if values.length != {len(f.params)} then IO.eprintln "wrong arity"; return 2',
                "        else",
                "          let env := fromArgs values",
                f'          if eval env pre{i} == 0 then IO.eprintln "precondition failed"; return 2',
                "          else",
                f"            match run env body{i} with",
                '            | none => IO.eprintln "VM fault"; return 3',
                '            | some value => IO.println ("PRATTLE_RESULT=" ++ toString value); return 0',
            ]
        )
    out.extend(['      IO.eprintln "unknown function"', "      return 2", ""])
    return "\n".join(out), witness_map, names


def kernel_check(lean_text, names, lean="lean", timeout=60, run_args=None, rich=False):
    require(type(timeout) is int and timeout > 0, "positive kernel timeout required")
    exe = shutil.which(lean)
    require(exe is not None, "Lean 4.19.0 executable required; set --lean")
    try:
        version = subprocess.run(
            [exe, "--version"], text=True, capture_output=True, timeout=10, check=True
        ).stdout
        require(
            re.match(r"Lean \(version 4\.19\.0[, )]", version) is not None,
            "certified VM requires Lean 4.19.0",
        )
        with tempfile.TemporaryDirectory(prefix="prattle-vm-") as tmp:
            path = Path(tmp) / "Program.lean"
            path.write_text(lean_text, encoding="utf-8")
            cmd = (
                [exe, str(path)]
                if run_args is None
                else [exe, "--run", str(path), "--", *run_args]
            )
            cp = subprocess.run(
                cmd, text=True, capture_output=True, timeout=timeout, check=False
            )
    except (OSError, subprocess.TimeoutExpired, subprocess.CalledProcessError) as e:
        raise PrattleError(f"certified kernel/VM failed: {type(e).__name__}") from e
    output = cp.stdout + "\n" + cp.stderr
    require(
        cp.returncode == 0,
        "certified kernel/VM rejected:\n" + output.replace(str(path), "Program.lean"),
    )
    actual = set()
    for match in re.finditer(
        r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
        output,
    ):
        name = match.group(1)
        axs = {x.strip() for x in (match.group(3) or "").split(",") if x.strip()}
        require(axs <= AXIOMS, f"disallowed axiom in {name}: {sorted(axs)}")
        require(name not in actual, "duplicate kernel theorem report")
        actual.add(name)
    require(
        actual == names,
        "kernel did not report every expected theorem or unexpected theorem emitted",
    )
    if run_args is not None and rich:
        results = re.findall(r"^PRATTLE_RICH_RESULT=(.+)$", cp.stdout, re.MULTILINE)
        require(len(results) == 1, "rich VM emitted no unique result")
        return json.loads(results[0])
    if run_args is not None:
        results = re.findall(r"^PRATTLE_RESULT=(-?\d+)$", cp.stdout, re.MULTILINE)
        require(len(results) == 1, "certified VM emitted no unique integer result")
        return int(results[0])
    return len(actual)


def manifest(source, text, witnesses, names):
    return {
        "format": MODE,
        "source_sha256": sha(source.encode("utf-8")),
        "program_sha256": sha(text.encode("utf-8")),
        "lean_version": "4.19.0",
        "theorems": sorted(names),
        "witnesses": witnesses,
        "target": "PrattleVM structured stack machine",
        "trusted": [
            "Python source parser and IR lowering",
            "Lean kernel, elaborator, standard library semantics",
            "Lean executable compiler/interpreter and host runtime",
            "manifest/check/run driver, filesystem, OS and hardware",
        ],
    }


def certified_build(source, out, lean="lean", timeout=60):
    out = Path(out)
    require(
        not out.exists() and out.parent.is_dir(),
        "output must be a new directory with existing parent",
    )
    text, witnesses, names = generate(source)
    kernel_check(text, names, lean, timeout)
    record = manifest(source, text, witnesses, names)
    with tempfile.TemporaryDirectory(prefix=".prattle-vm-", dir=out.parent) as tmp:
        staged = Path(tmp) / "build"
        staged.mkdir()
        (staged / "Program.lean").write_bytes(text.encode("utf-8"))
        (staged / "assurance.json").write_text(
            json.dumps(record, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
        require(not out.exists(), "refusing to overwrite output")
        os.rename(staged, out)
    return record


def regenerate(source, build):
    build = Path(build)
    require(
        {x.name for x in build.iterdir()} == {"Program.lean", "assurance.json"},
        "unexpected certified artifact set",
    )
    supplied = json.loads((build / "assurance.json").read_text(encoding="utf-8"))
    require(supplied.get("format") == MODE, "not a certified VM manifest")
    require(
        supplied.get("source_sha256") == sha(source.encode("utf-8")),
        "source digest mismatch",
    )
    # Witnesses are untrusted hints. The regenerated witness theorem must
    # check in Lean; never run a supplied .lean file.
    text, witnesses, names = generate(source, supplied["witnesses"])
    record = manifest(source, text, witnesses, names)
    require(record == supplied, "certified manifest differs from regenerated record")
    require(
        (build / "Program.lean").read_bytes() == text.encode("utf-8"),
        "certified program differs from regenerated source",
    )
    return text, names, record


def certified_check(source, build, lean="lean", timeout=60):
    text, names, record = regenerate(source, build)
    kernel_check(text, names, lean, timeout)
    return record


def certified_run(source, build, func, args, lean="lean", timeout=60):
    text, names, record = regenerate(source, build)
    require(func in record["witnesses"], "unknown certified function")
    require(
        all(type(x) is int for x in args), "certified arguments must be exact integers"
    )
    require(
        len(args) == len(record["witnesses"][func]), "wrong certified function arity"
    )
    # Explicit proof-only check before launching the executable entry point.
    kernel_check(text, names, lean, timeout)
    return kernel_check(text, names, lean, timeout, [func, *map(str, args)])
