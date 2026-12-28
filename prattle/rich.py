"""Source-bound rich certified profile. The actual compiler/VM live in RichVM.lean.

The Python AST and typed lowering are still trusted. The Lean kernel proves
successful execution of the lowered program under each checked precondition.
Runtime faults are explicit; no solver verdict is evidence for correctness.
"""

from __future__ import annotations

import ast
import json
import os
import tempfile
from dataclasses import dataclass
from importlib.resources import files
from pathlib import Path

import z3

from .certified import kernel_check, sha
from .errors import PrattleError, require
from .frontend import (
    BOOL,
    BOUNDS,
    INT,
    LIST,
    SEQ,
    list_mutation,
    loop_parts,
    parse,
)

MODE = "certified-rich-vm-1"
CORE = {
    f"PrattleRich.{n}"
    for n in (
        "guardThen_some",
        "andThen_true",
        "quant_congr",
        "quant_all_true",
        "index_nat",
        "fold_congr",
        "fold_invariant",
        "fold_typed",
        "single_bind",
        "compile_correct",
        "run_correct",
    )
}
MAX_TERMS = 16000
MAX_WITNESS_LENGTH = 4096


@dataclass(frozen=True)
class T:
    kind: str
    args: tuple
    ty: str


def integer(n, ty=INT):
    return T("lit", (int(n),), ty)


def seq(ty=SEQ):
    return T("seq", (), ty)


def var(i, ty):
    return T("var", (i,), ty)


def unary(op, a, ty=INT):
    return T("un", (op, a), ty)


def binop(op, a, b, ty=INT):
    return T("bin", (op, a, b), ty)


def retag(t, ty):
    return T(t.kind, t.args, ty)


def isint(ty):
    return ty == INT or ty in BOUNDS


def typematch(a, b):
    return a == b or (isint(a) and isint(b))


def ite(c, a, b, n=None):
    require(c.ty == BOOL and typematch(a.ty, b.ty), "rich conditional type mismatch", n)
    return T("ite", (c, a, b), a.ty if a.ty == b.ty else INT)


def ands(items):
    require(all(x.ty == BOOL for x in items), "rich proof expression must be Boolean")
    items = [x for x in items if x != integer(1, BOOL)]
    if not items:
        return integer(1, BOOL)
    out = items[-1]
    for x in reversed(items[:-1]):
        out = T("andE", (x, out), BOOL)
    return out


def neg(x):
    return ite(x, integer(0, BOOL), integer(1, BOOL))


def arith(op, a, b, n):
    require(isint(a.ty) and isint(b.ty), "rich integer arithmetic required", n)
    names = {
        ast.Add: "add",
        ast.Sub: "sub",
        ast.Mult: "mul",
        ast.FloorDiv: "div",
        ast.Mod: "mod",
    }
    require(type(op) in names, "unsupported rich operation", n)
    return binop(names[type(op)], a, b)


def comparison(op, a, b, n):
    if isinstance(op, (ast.Eq, ast.NotEq)):
        require(typematch(a.ty, b.ty), "rich equality type mismatch", n)
        t = binop("eq", a, b, BOOL)
        return neg(t) if isinstance(op, ast.NotEq) else t
    require(isint(a.ty) and isint(b.ty), "rich order needs integers", n)
    if isinstance(op, ast.Gt):
        a, b, op = b, a, ast.Lt()
    if isinstance(op, ast.GtE):
        a, b, op = b, a, ast.LtE()
    require(isinstance(op, (ast.Lt, ast.LtE)), "unsupported comparison", n)
    return binop("lt" if isinstance(op, ast.Lt) else "le", a, b, BOOL)


def bound(t, ty):
    if ty not in BOUNDS:
        return integer(1, BOOL)
    lo, hi = BOUNDS[ty]
    return ands([binop("le", integer(lo), t, BOOL), binop("le", t, integer(hi), BOOL)])


def bind(i, a, b):
    return T("letE", (i, a, b), b.ty)


def checked(t, ty, i):
    """Check a refinement at actual initialization/assignment/return."""
    require(typematch(t.ty, ty), "rich assignment or return type mismatch")
    if ty not in BOUNDS:
        return retag(t, ty)
    v = var(i, ty)
    return bind(i, t, T("guard", (bound(v, ty), v), ty))


@dataclass
class Fn:
    name: str
    params: list[tuple[str, str]]
    ret: str
    result_idx: int
    pre: T
    post: T
    body: T
    loop: object = None


@dataclass
class Loop:
    count: T
    initial: T
    step: T
    inv: T
    folded: T
    result: T
    idx: int
    acc: int
    ty: str


class Lowerer:
    def __init__(self, program):
        self.program = program
        self.current = None
        self.next_slot = 0
        self.steps = 0
        self.stack = []
        self.loop = None

    def slot(self):
        i = self.next_slot
        self.next_slot += 1
        return i

    def expression(self, n, env, old=None):
        ex = lambda x: self.expression(x, env, old)
        if isinstance(n, ast.Constant):
            return integer(n.value, BOOL if type(n.value) is bool else INT)
        if isinstance(n, ast.Name):
            require(n.id in env, f"unbound rich variable {n.id!r}", n)
            return env[n.id]
        if isinstance(n, (ast.Tuple, ast.List)):
            res = seq(LIST if isinstance(n, ast.List) else SEQ)
            for item in n.elts:
                v = ex(item)
                require(isint(v.ty), "rich collection elements must be int", n)
                res = binop("append", res, v, res.ty)
            return res
        if isinstance(n, ast.UnaryOp):
            a = ex(n.operand)
            if isinstance(n.op, ast.Not):
                return neg(a)
            require(isint(a.ty), "integer sign required", n)
            return a if isinstance(n.op, ast.UAdd) else unary("neg", a)
        if isinstance(n, ast.BinOp):
            return arith(n.op, ex(n.left), ex(n.right), n)
        if isinstance(n, ast.BoolOp):
            items = [ex(x) for x in n.values]
            if isinstance(n.op, ast.And):
                return ands(items)
            return neg(ands([neg(x) for x in items]))
        if isinstance(n, ast.Compare):
            items = [ex(x) for x in [n.left, *n.comparators]]
            return ands(
                [comparison(o, a, b, n) for o, a, b in zip(n.ops, items, items[1:])]
            )
        if isinstance(n, ast.IfExp):
            return ite(ex(n.test), ex(n.body), ex(n.orelse), n)
        if isinstance(n, ast.Subscript):
            a, i = ex(n.value), ex(n.slice)
            require(
                a.ty in (SEQ, LIST) and isint(i.ty),
                "rich indexing needs collection and integer",
                n,
            )
            return binop("get", a, i)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
            name = n.func.id
            if name == "old":
                require(
                    old is not None and n.args[0].id in old, "invalid rich old()", n
                )
                return old[n.args[0].id]
            if name in ("forall", "exists"):
                binder, lo, hi, predicate = n.args
                a, b = ex(lo), ex(hi)
                require(
                    isint(a.ty) and isint(b.ty),
                    "rich quantifier bounds must be integer",
                    n,
                )
                require(binder.id not in env, "rich quantifier binder must be fresh", n)
                slot = self.slot()
                p = self.expression(predicate, {**env, binder.id: var(slot, INT)}, old)
                require(p.ty == BOOL, "rich quantifier predicate must be Boolean", n)
                return T("quantifier", (name == "forall", a, b, slot, p), BOOL)
            args = [ex(x) for x in n.args]
            if name == "len":
                require(
                    len(args) == 1 and args[0].ty in (LIST, SEQ),
                    "invalid rich len()",
                    n,
                )
                return unary("length", args[0])
            if name in ("tuple", "list"):
                require(
                    len(args) == 1 and args[0].ty in (LIST, SEQ),
                    "invalid collection copy",
                    n,
                )
                return retag(args[0], SEQ if name == "tuple" else LIST)
            if name in ("abs", "min", "max"):
                require(
                    len(args) == (1 if name == "abs" else 2)
                    and all(isint(x.ty) for x in args),
                    "invalid rich builtin",
                    n,
                )
                a = args[0]
                if name == "abs":
                    return ite(binop("lt", a, integer(0), BOOL), unary("neg", a), a)
                b = args[1]
                c = binop("le", a, b, BOOL)
                return ite(c, a, b) if name == "min" else ite(c, b, a)
            require(name in self.program.functions, "unknown rich call", n)
            return self.call(name, args, n)
        raise PrattleError(
            f"line {getattr(n, 'lineno', '?')}: unsupported rich expression"
        )

    def call(self, name, args, n):
        f = self.program.functions[name]
        require(
            name not in self.stack and f.decrease is None,
            "rich recursion not supported",
            n,
        )
        require(len(args) == len(f.params), "rich call arity mismatch", n)
        bindings = []
        env = {}
        for (p, ty), arg in zip(f.params.items(), args):
            i = self.slot()
            bindings.append((i, checked(arg, ty, self.slot())))
            env[p] = var(i, ty)
        # All actual call arguments are evaluated exactly once, before the
        # precondition and body. No caller may silently assume the precondition.
        pre = ands([self.expression(x, env) for x in f.requires])
        self.stack.append(name)
        try:
            body = self.block(f, f.node.body, env, allow_loop=False)
        finally:
            self.stack.pop()
        # A literal true guard is definitionally the identity. Avoid obscuring
        # nested pure calls behind an unnecessary Option bind.
        if pre != integer(1, BOOL):
            body = T("guard", (pre, body), body.ty)
        for i, arg in reversed(bindings):
            body = bind(i, arg, body)
        return body

    def assignment(self, f, s, env):
        m = list_mutation(s)
        if m:
            name, method, args = m
            require(name in env, "rich mutation needs initialized owned list", s)
            if method == "pop":
                return name, unary("pop", env[name], LIST)
            require(method == "append", "unsupported rich list mutation", s)
            v = self.expression(args[0], env)
            require(isint(v.ty), "rich append requires integer", s)
            return name, binop("append", env[name], v, LIST)
        if isinstance(s, ast.AnnAssign):
            name = s.target.id
            v = self.expression(s.value, env)
        elif isinstance(s, ast.Assign):
            require(
                isinstance(s.targets[0], ast.Name),
                "rich indexed assignment not supported",
                s,
            )
            name = s.targets[0].id
            require(name in env, "assignment to unavailable local", s)
            v = self.expression(s.value, env)
        elif isinstance(s, ast.AugAssign):
            name = s.target.id
            require(name in env, "update to unavailable local", s)
            v = arith(s.op, env[name], self.expression(s.value, env), s)
        else:
            raise PrattleError(f"line {s.lineno}: unsupported rich statement")
        return name, checked(v, f.locals[name], self.slot())

    def block(self, f, stmts, env, allow_loop=True):
        self.steps += 1
        require(self.steps <= 2048, "rich control-flow expansion exceeds limit")
        require(stmts, "rich function path has no return")
        s, *rest = stmts
        if isinstance(s, ast.Return):
            # Reject trailing unsupported code instead of silently erasing it.
            require(not rest, "rich return must end its block", s)
            return checked(self.expression(s.value, env), f.ret, self.slot())
        if isinstance(s, ast.If):
            c = self.expression(s.test, env)

            def branch(b):
                if b and isinstance(b[-1], ast.Return):
                    return self.block(f, b, env, False)
                return self.block(f, b + rest, env, False)

            return ite(c, branch(s.body), branch(s.orelse), s)
        if isinstance(s, ast.Pass):
            return self.block(f, rest, env, allow_loop)
        if isinstance(s, ast.Assert):
            c = self.expression(s.test, env)
            require(c.ty == BOOL, "rich assert needs Boolean", s)
            b = self.block(f, rest, env, allow_loop)
            return T("guard", (c, b), b.ty)
        if (
            isinstance(s, ast.Expr)
            and isinstance(s.value, ast.Call)
            and isinstance(s.value.func, ast.Name)
            and s.value.func.id == "prove"
        ):
            c = self.expression(s.value.args[0], env)
            require(c.ty == BOOL, "rich prove needs Boolean", s)
            b = self.block(f, rest, env, allow_loop)
            return T("guard", (c, b), b.ty)
        require(
            not isinstance(s, (ast.For, ast.While)),
            "rich dynamic loops need the scalar profile or an upcoming rich induction extension",
            s,
        )
        name, value = self.assignment(f, s, env)
        i = self.slot()
        b = self.block(f, rest, {**env, name: var(i, value.ty)}, allow_loop)
        return bind(i, value, b)

    def loop_body(self, f, stmts, env, name):
        if not stmts:
            return env[name]
        s, *rest = stmts
        if isinstance(s, ast.Pass):
            return self.loop_body(f, rest, env, name)
        if isinstance(s, ast.If):
            c = self.expression(s.test, env)
            return ite(
                c,
                self.loop_body(f, s.body + rest, env, name),
                self.loop_body(f, s.orelse + rest, env, name),
                s,
            )
        target, value = self.assignment(f, s, env)
        require(target == name, "rich loop currently permits one accumulator", s)
        slot = self.slot()
        return bind(
            slot,
            value,
            self.loop_body(f, rest, {**env, name: var(slot, value.ty)}, name),
        )

    def lower_loop(self, f, params):
        require(
            len(f.node.body) == 3
            and isinstance(f.node.body[0], ast.AnnAssign)
            and isinstance(f.node.body[1], ast.For)
            and isinstance(f.node.body[2], ast.Return),
            "rich range induction currently needs one accumulator declaration, range and return",
            f.node,
        )
        init, loop, ret = f.node.body
        name, value = self.assignment(f, init, params)
        ty = value.ty
        require(
            ty in (INT, LIST, SEQ),
            "rich loop accumulator must be int or sequence",
            init,
        )
        invs, _, work = loop_parts(loop)
        require(invs, "rich range requires an invariant", loop)
        args = loop.iter.args
        require(
            len(args) in (1, 2),
            "rich range currently supports positive unit stride",
            loop,
        )
        start = integer(0) if len(args) == 1 else self.expression(args[0], params)
        stop = self.expression(args[-1], params)
        require(
            isint(start.ty) and isint(stop.ty),
            "rich range bounds must be integer",
            loop,
        )
        count = binop("sub", stop, start)
        idx, acc = self.slot(), self.slot()
        head = {
            **params,
            name: var(acc, ty),
            loop.target.id: binop("add", start, var(idx, INT)),
        }
        invariant = ands([self.expression(e, head) for e in invs])
        step = self.loop_body(f, work, head, name)
        folded = T("fold", (count, value, idx, acc, step), ty)
        result = checked(
            self.expression(ret.value, {**params, name: var(acc, ty)}),
            f.ret,
            self.slot(),
        )
        self.loop = Loop(count, value, step, invariant, folded, result, idx, acc, ty)
        return bind(acc, folded, result)

    def lower(self, f):
        self.current = f
        self.next_slot = len(f.params) + 1
        self.steps = 0
        self.stack = [f.node.name]
        require(
            f.ensures and f.decrease is None,
            "rich certified functions require ensures and no recursion",
            f.node,
        )
        params = {n: var(i, ty) for i, (n, ty) in enumerate(f.params.items())}
        idx = len(params)
        pre = ands(
            [
                *[bound(params[p], ty) for p, ty in f.params.items()],
                *[self.expression(e, params) for e in f.requires],
            ]
        )
        post = ands(
            [
                bound(var(idx, f.ret), f.ret),
                *[
                    self.expression(e, {**params, "result": var(idx, f.ret)}, params)
                    for e in f.ensures
                ],
            ]
        )
        has_loop = any(isinstance(x, (ast.For, ast.While)) for x in ast.walk(f.node))
        body = (
            self.lower_loop(f, params)
            if has_loop
            else self.block(f, f.node.body, params)
        )
        return Fn(
            f.node.name, list(f.params.items()), f.ret, idx, pre, post, body, self.loop
        )


def render(t):
    budget = MAX_TERMS

    def r(x):
        nonlocal budget
        budget -= 1
        require(budget >= 0, "rich IR expansion exceeds limit")
        k, a = x.kind, x.args
        if k == "lit":
            return f"(.lit (.int ({a[0]})))"
        if k == "seq":
            return "(.lit (.seq []))"
        if k == "var":
            return f"(.var {a[0]})"
        if k == "un":
            return f"(.un .{a[0]} {r(a[1])})"
        if k == "bin":
            return f"(.bin .{a[0]} {r(a[1])} {r(a[2])})"
        if k == "andE":
            return f"(.andE {r(a[0])} {r(a[1])})"
        if k == "ite":
            return f"(.ite {r(a[0])} {r(a[1])} {r(a[2])})"
        if k == "letE":
            return f"(.letE {a[0]} {r(a[1])} {r(a[2])})"
        if k == "quantifier":
            return f"(.quantifier {str(a[0]).lower()} {r(a[1])} {r(a[2])} {a[3]} {r(a[4])})"
        if k == "guard":
            return f"(.guard {r(a[0])} {r(a[1])})"
        if k == "fold":
            return f"(.fold {r(a[0])} {r(a[1])} {a[2]} {a[3]} {r(a[4])})"
        raise PrattleError("unknown rich term")

    return r(t)


def witness_value(v, ty):
    if ty == SEQ:
        require(
            isinstance(v, list)
            and len(v) <= MAX_WITNESS_LENGTH
            and all(type(x) is int for x in v),
            "expected exact integer sequence",
        )
        return "(.seq [" + ", ".join(f"({x})" for x in v) + "])"
    if ty == BOOL:
        require(type(v) is bool, "expected Boolean")
        return f"(.int {int(v)})"
    require(type(v) is int, "expected exact integer")
    return f"(.int ({v}))"


def find_witness(f):
    """Untrusted SMT proposal, with exact successful Lean evaluation afterwards."""
    seqsort = z3.SeqSort(z3.IntSort())
    values = [
        z3.Const(f"x{i}", seqsort) if ty == SEQ else z3.Int(f"x{i}")
        for i, (_, ty) in enumerate(f.params)
    ]

    bound_vars = {}

    def translate(t):
        k, a = t.kind, t.args
        if k == "lit":
            return z3.IntVal(a[0]), z3.BoolVal(True)
        if k == "var":
            return (
                bound_vars[a[0]] if a[0] in bound_vars else values[a[0]]
            ), z3.BoolVal(True)
        if k == "seq":
            return z3.Empty(seqsort), z3.BoolVal(True)
        if k == "un":
            v, ok = translate(a[1])
            return (-v if a[0] == "neg" else z3.Length(v)), ok
        if k == "andE":
            x, xo = translate(a[0])
            y, yo = translate(a[1])
            return z3.If(x == 1, y, 0), z3.And(xo, z3.If(x == 1, yo, True))
        if k == "ite":
            c, ok = translate(a[0])
            v, vo = translate(a[1])
            w, wo = translate(a[2])
            return z3.If(c != 0, v, w), z3.And(ok, z3.If(c != 0, vo, wo))
        if k == "quantifier":
            universal, lo, hi, slot, pred = a
            l, lok = translate(lo)
            h, hok = translate(hi)
            j = z3.Int(f"q{slot}")
            bound_vars[slot] = j
            try:
                pv, pok = translate(pred)
            finally:
                del bound_vars[slot]
            within = z3.And(l <= j, j < h)
            total = z3.ForAll([j], z3.Implies(within, pok))
            truth = (
                z3.ForAll([j], z3.Implies(within, pv == 1))
                if universal
                else z3.Exists([j], z3.And(within, pv == 1))
            )
            return z3.If(truth, 1, 0), z3.And(lok, hok, total)
        require(k == "bin", "unsupported rich precondition witness term")
        op, x, y = a
        x, xo = translate(x)
        y, yo = translate(y)
        ok = z3.And(xo, yo)
        if op == "add":
            return x + y, ok
        if op == "sub":
            return x - y, ok
        if op == "mul":
            return x * y, ok
        if op in ("div", "mod"):
            q = z3.If(y > 0, x / y, (-x) / (-y))
            return (q if op == "div" else x - y * q), z3.And(ok, y != 0)
        if op == "get":
            j = z3.If(y < 0, y + z3.Length(x), y)
            return x[j], z3.And(ok, j >= 0, j < z3.Length(x))
        if op == "append":
            return z3.Concat(x, z3.Unit(y)), ok
        c = {"eq": lambda: x == y, "lt": lambda: x < y, "le": lambda: x <= y}[op]()
        return z3.If(c, 1, 0), ok

    s = z3.Solver()
    s.set(timeout=5000)
    expr, ok = translate(f.pre)
    s.add(ok, expr == 1)
    for v, (_, ty) in zip(values, f.params):
        if ty == SEQ:
            s.add(z3.Length(v) <= MAX_WITNESS_LENGTH)
        if ty == BOOL:
            s.add(z3.Or(v == 0, v == 1))
    require(s.check() == z3.sat, f"no rich precondition witness for {f.name}")
    m = s.model()
    out = []
    for v, (_, ty) in zip(values, f.params):
        if ty == SEQ:
            n = m.eval(z3.Length(v), model_completion=True).as_long()
            out.append(
                [m.eval(v[j], model_completion=True).as_long() for j in range(n)]
            )
        else:
            x = m.eval(v, model_completion=True).as_long()
            out.append(bool(x) if ty == BOOL else x)
    return out


def lean_type(ty):
    return "List Int" if ty in (LIST, SEQ) else "Bool" if ty == BOOL else "Int"


def lean_value(term, ty):
    if ty in (LIST, SEQ):
        return f"(.seq {term})"
    if ty == BOOL:
        return f"(truth {term})"
    return f"(.int {term})"


def generate(source, witnesses=None):
    program = parse(source)
    funcs = [Lowerer(program).lower(f) for f in program.functions.values()]
    names = set(CORE)
    if witnesses is not None:
        require(set(witnesses) == {f.name for f in funcs}, "rich witness names differ")
    core = files("prattle").joinpath("RichVM.lean").read_text(encoding="utf-8")
    out = [core, "open PrattleRich"]
    records = {}
    signatures = {}
    for i, f in enumerate(funcs):
        for d, t in (("pre", f.pre), ("post", f.post)):
            out.append(f"def {d}{i} : Expr := {render(t)}")
        if f.loop is None:
            out.append(f"def body{i} : Expr := {render(f.body)}")
        else:
            lp = f.loop
            for d, t in (
                ("count", lp.count),
                ("initial", lp.initial),
                ("step", lp.step),
                ("inv", lp.inv),
                ("result", lp.result),
            ):
                out.append(f"def {d}{i} : Expr := {render(t)}")
            out.append(
                f"def loop{i} : Expr := .fold count{i} initial{i} {lp.idx} {lp.acc} step{i}"
            )
            out.append(f"def body{i} : Expr := .letE {lp.acc} loop{i} result{i}")
        w = find_witness(f) if witnesses is None else witnesses[f.name]
        require(
            isinstance(w, list) and len(w) == len(f.params),
            "rich witness arity mismatch",
        )
        args = ", ".join(witness_value(x, ty) for x, (_, ty) in zip(w, f.params))
        records[f.name] = w
        signatures[f.name] = {"params": [ty for _, ty in f.params], "result": f.ret}
        name = f"rich_witness{i}"
        out.extend(
            [
                f"theorem {name} : eval (fromArgs [{args}]) pre{i} = some (.int 1) := by decide",
                f"#print axioms {name}",
            ]
        )
        names.add(name)
        binders = " ".join(
            f"(x{j} : {lean_type(ty)})" for j, (_, ty) in enumerate(f.params)
        )
        call = " ".join(f"x{j}" for j in range(len(f.params)))
        vals = ", ".join(lean_value(f"x{j}", ty) for j, (_, ty) in enumerate(f.params))
        env = f"(fromArgs [{vals}])"
        r = lean_value("r", f.ret)
        common = f"{binders} (h : eval {env} pre{i} = some (.int 1))"
        simp_defs = "eval, unary, binary, branch, truth, update, fromArgs, index, Option.bind, Value.int.injEq, Value.seq.injEq"
        if program.functions[f.name].calls:
            simp_defs += ", guardThen"

        def tactic(
            defs, simp_defs=simp_defs, params=f.params, step=False, exit_loop=False
        ):
            ds = ", ".join([*defs, simp_defs])
            cases = [
                f"  | (cases x{j} <;> simp_all [{ds}] <;> try omega; done)"
                for j, (_, ty) in enumerate(params)
                if ty == SEQ
            ]
            indices = []
            for k, (_, ty) in enumerate(params):
                if step and ty == SEQ:
                    indices.extend(
                        [
                            f"  | simp_all [{ds}]",
                            "    have hnonneg : ¬ ((j : Int) < 0) := by omega",
                            f"    have hidx : j < x{k}.length := by omega",
                            "    simp [hnonneg, List.getElem?_eq_getElem hidx] <;> omega",
                            "    done",
                        ]
                    )
            prefix = []
            for k, (_, ty) in enumerate(params):
                if step and ty == SEQ:
                    prefix.extend(
                        [
                            f"  | simp_all [{ds}]",
                            "    have hnonneg : ¬ ((j : Int) < 0) := by omega",
                            f"    have hidx : j < x{k}.length := by omega",
                            "    simp [hnonneg, List.getElem?_eq_getElem hidx]",
                            "    have hl := hi.1",
                            "    constructor",
                            "    · omega",
                            "    · intro k hk",
                            "      have hknonneg : ¬ ((k : Int) < 0) := by omega",
                            "      by_cases hkj : k < j",
                            "      · have hka : k < a.length := by omega",
                            "        have hp := hi.2 k hkj",
                            "        simpa [hknonneg, List.getElem?_append_left hka] using hp",
                            "      · have hkeq : k = j := by omega",
                            "        subst k",
                            "        have hjlen : a.length = j := by omega",
                            "        have hjle : a.length ≤ j := by omega",
                            "        simp [hnonneg, List.getElem?_append_right hjle, hjlen, List.getElem?_eq_getElem hidx]",
                            "    done",
                        ]
                    )
            exit_cases = []
            if exit_loop:
                exit_cases = [
                    f"  | simp_all [{ds}]",
                    "    have hn : max n 0 = n := by omega",
                    "    constructor",
                    "    · omega",
                    "    · simpa [hn] using hi.2",
                    "    done",
                ]
            return [
                "  first",
                *prefix,
                *exit_cases,
                f"  | (simp_all [{ds}]; done)",
                f"  | (simp_all [{ds}] <;> omega; done)",
                *indices,
                *cases,
                f"  | (simp_all [{ds}] <;> grind; done)",
                f"  | (simp_all [{ds}] <;> repeat' (first | split at h | split) <;> try simp_all <;> omega; done)",
            ]

        def theorem(name, statement, proof):
            out.extend(
                [f"theorem {name} {statement} := by", *proof, f"#print axioms {name}"]
            )
            names.add(name)

        facts = []
        ds = [f"pre{i}", f"post{i}", f"body{i}"]
        if f.loop is not None:
            lp = f.loop
            aty = lean_type(lp.ty)
            a, b = lean_value("a", lp.ty), lean_value("b", lp.ty)

            def head(j, value, env=env, lp=lp):
                return f"(update (update {env} {lp.idx} (.int (Int.ofNat ({j})))) {lp.acc} {value})"

            c = f"count{i}"
            v = f"initial{i}"
            inv = f"inv{i}"
            step = f"step{i}"
            folded = f"loop{i}"
            theorem(
                f"rich_count{i}",
                f"{common} : ∃ n : Int, eval {env} {c} = some (.int n)",
                tactic([f"pre{i}", c]),
            )
            theorem(
                f"rich_init{i}",
                f"{common} : ∃ a : {aty}, eval {env} {v} = some {a} ∧ eval {head('0', a)} {inv} = some (.int 1)",
                tactic([f"pre{i}", v, inv]),
            )
            theorem(
                f"rich_step{i}",
                f"{common} (n : Int) (hc : eval {env} {c} = some (.int n)) (j : Nat) (a : {aty}) (hj : j < n.toNat) (hi : eval {head('j', a)} {inv} = some (.int 1)) : ∃ b : {aty}, eval {head('j', a)} {step} = some {b} ∧ eval {head('j+1', b)} {inv} = some (.int 1)",
                tactic([f"pre{i}", c, step, inv], step=True),
            )
            encode = "Value.seq" if lp.ty in (SEQ, LIST) else "Value.int"
            statement = f"{common} : ∃ n : Int, ∃ b : {aty}, eval {env} {c} = some (.int n) ∧ eval {env} {folded} = some {b} ∧ eval {head('n.toNat', b)} {inv} = some (.int 1)"
            theorem(
                f"rich_loop{i}",
                statement,
                [
                    f"  obtain ⟨n, hn⟩ := rich_count{i} {call} h",
                    f"  obtain ⟨a, ha, haInv⟩ := rich_init{i} {call} h",
                    f"  obtain ⟨b, hb, hbInv⟩ := fold_typed {encode} (fun j a => eval (update (update {env} {lp.idx} (.int (Int.ofNat j))) {lp.acc} a) {step}) a n.toNat (fun j a => eval {head('j', a)} {inv} = some (.int 1)) haInv (rich_step{i} {call} h n hn)",
                    f"  exact ⟨n, b, hn, by simp only [{folded}, eval, ha, hn, Option.some_bind]; exact hb, hbInv⟩",
                ],
            )
            facts = [f"  obtain ⟨n, b, hc, hf, hi⟩ := rich_loop{i} {call} h"]
            # Expose the folded expression via its declared constant so hf rewrites
            # exactly the expression executed by the compiler.
            ds.extend([c, inv, f"result{i}"])
        st = f"{common} : ∃ r : {lean_type(f.ret)}, eval {env} body{i} = some {r} ∧ eval (update {env} {f.result_idx} {r}) post{i} = some (.int 1)"
        theorem(
            f"rich_contract{i}", st, [*facts, *tactic(ds, exit_loop=f.loop is not None)]
        )
        theorem(
            f"rich_execution{i}",
            st.replace("eval " + env + " body", "run " + env + " body"),
            ["  rw [run_correct]", f"  exact rich_contract{i} {call} h"],
        )
    # Parse each input as a JSON value, check its declared type and arity,
    # and execute the *same* proved stack compiler. All untrusted inputs are
    # parsed in Lean (Python merely canonicalizes and transports JSON).
    out.extend(
        [
            "",
            "def parseVal (ty : String) (s : String) : Option Value :=",
            '  if ty == "seq" then',
            "    match Lean.Json.parse s with",
            "    | .ok (.arr xs) => (xs.toList.mapM fun (j : Lean.Json) => j.getInt?.toOption).map Value.seq",
            "    | _ => none",
            '  else if ty == "bool" then',
            '    if s == "true" then some (.int 1) else if s == "false" then some (.int 0) else none',
            "  else s.toInt?.map Value.int",
            "",
            "def parseArgs : List String → List String → Option (List Value)",
            "  | [], [] => some []",
            "  | ty::tys, arg::args => do",
            "    let v ← parseVal ty arg",
            "    let vs ← parseArgs tys args",
            "    pure (v::vs)",
            "  | _, _ => none",
            "",
            "def showVal : Value → String",
            "  | .int n => toString n",
            "  | .seq xs => Lean.Json.compress (Lean.toJson xs)",
            "",
            "def main (args : List String) : IO UInt32 := do",
            "  match args with",
            '  | [] => IO.eprintln "function required"; return 2',
            "  | fn :: rest =>",
        ]
    )
    for i, f in enumerate(funcs):
        tys = ", ".join(
            json.dumps("seq" if ty == SEQ else "bool" if ty == BOOL else "int")
            for _, ty in f.params
        )
        out.extend(
            [
                f'    if fn == "{f.name}" then',
                f"      match parseArgs [{tys}] rest with",
                '      | none => IO.eprintln "wrong arity or argument type"; return 2',
                "      | some args =>",
                "        let env := fromArgs args",
                f'        if eval env pre{i} != some (.int 1) then IO.eprintln "precondition failed"; return 2',
                f"        else match run env body{i} with",
                '        | none => IO.eprintln "rich VM fault"; return 3',
                '        | some v => IO.println ("PRATTLE_RICH_RESULT=" ++ showVal v); return 0',
            ]
        )
    out.extend(['    IO.eprintln "unknown function"', "    return 2", ""])
    return "\n".join(out), records, names, signatures


def manifest(source, text, witnesses, names, signatures):
    return {
        "format": MODE,
        "source_sha256": sha(source.encode()),
        "program_sha256": sha(text.encode()),
        "lean_version": "4.19.0",
        "theorems": sorted(names),
        "witnesses": witnesses,
        "signatures": signatures,
        "target": "PrattleRich stack VM",
        "trusted": [
            "Python AST/type/lowering",
            "Lean kernel, elaborator, runtime and host",
            "gateway and reviewed specifications",
        ],
    }


def build(source, out, lean="lean", timeout=60):
    out = Path(out)
    require(
        not out.exists() and out.parent.is_dir(),
        "output must be a new directory with existing parent",
    )
    text, w, n, s = generate(source)
    kernel_check(text, n, lean, timeout)
    record = manifest(source, text, w, n, s)
    with tempfile.TemporaryDirectory(prefix=".prattle-rich-", dir=out.parent) as tmp:
        staged = Path(tmp) / "build"
        staged.mkdir()
        (staged / "Program.lean").write_text(text, encoding="utf-8")
        (staged / "assurance.json").write_text(
            json.dumps(record, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
        require(not out.exists(), "refusing to overwrite output")
        os.rename(staged, out)
    return record


def regenerate(source, path):
    path = Path(path)
    require(
        {x.name for x in path.iterdir()} == {"Program.lean", "assurance.json"},
        "unexpected rich artifact set",
    )
    r = json.loads((path / "assurance.json").read_text())
    require(
        r.get("format") == MODE and r.get("source_sha256") == sha(source.encode()),
        "rich profile or source digest mismatch",
    )
    text, w, n, s = generate(source, r["witnesses"])
    require(manifest(source, text, w, n, s) == r, "rich manifest differs")
    require(
        (path / "Program.lean").read_bytes() == text.encode(), "rich artifact differs"
    )
    return text, n, r


def check(source, path, lean="lean", timeout=60):
    text, n, r = regenerate(source, path)
    kernel_check(text, n, lean, timeout)
    return r


def run(source, path, func, args, lean="lean", timeout=60):
    text, n, r = regenerate(source, path)
    sig = r["signatures"].get(func)
    require(
        sig is not None and len(args) == len(sig["params"]),
        "unknown function or wrong rich arity",
    )
    for x, ty in zip(args, sig["params"]):
        witness_value(x, ty)
    kernel_check(text, n, lean, timeout)
    result = kernel_check(
        text,
        n,
        lean,
        timeout,
        [func, *[json.dumps(x, separators=(",", ":")) for x in args]],
        rich=True,
    )
    if sig["result"] == BOOL:
        require(type(result) is int and result in (0, 1), "invalid Boolean result")
        return bool(result)
    witness_value(result, sig["result"])
    return result
