"""Verification-condition generation via symbolic execution and inductive loops.

Every proof query asks whether path assumptions AND NOT(goal) is satisfiable.
Only UNSAT discharges an obligation. Recursion is well-founded; no eval/exec.
"""

from __future__ import annotations

import ast
import hashlib
from dataclasses import dataclass, field

import z3

from .errors import PrattleError, require
from .frontend import (
    BOOL,
    BOUNDS,
    INT,
    LIST,
    NUMERIC,
    SEQ,
    Function,
    Program,
    list_mutation,
    literal_step,
    loop_parts,
    marker,
    single_argument,
)
from .smt import query_solver


@dataclass(frozen=True)
class Value:
    ty: str
    term: z3.ExprRef


@dataclass
class State:
    env: dict[str, Value]
    facts: list[z3.BoolRef] = field(default_factory=list)
    old: dict[str, Value] = field(default_factory=dict)
    flow: str = "normal"

    def fork(self, *facts):
        return State(dict(self.env), [*self.facts, *facts], dict(self.old), self.flow)


@dataclass
class Obligation:
    function: str
    kind: str
    line: int
    expected: str
    result: str
    query: str
    query_sha256: str
    model: str | None = None


class VerificationFailure(PrattleError):
    def __init__(self, ob, reason=None):
        self.obligation = ob
        super().__init__(
            f"{ob.function} line {ob.line}: {ob.kind}: expected {ob.expected}, got {ob.result}"
            + (f" ({reason})" if reason else "")
            + (f"\nCounterexample: {ob.model}" if ob.model else "")
        )


def sort(ty):
    if ty in NUMERIC:
        return z3.IntSort()
    if ty == BOOL:
        return z3.BoolSort()
    if ty in (SEQ, LIST):
        return z3.SeqSort(z3.IntSort())
    raise PrattleError("unsupported type")


def val(ty, term):
    return Value(ty, term)


def expect(v, ty, node):
    require(
        v.ty == ty or (v.ty in NUMERIC and ty in NUMERIC),
        f"expected {ty}, found {v.ty}",
        node,
    )
    return v.term


def seqterm(v, node):
    require(v.ty in (SEQ, LIST), "expected integer tuple or owned list", node)
    return v.term


def range_fact(v):
    if v.ty not in BOUNDS:
        return None
    lo, hi = BOUNDS[v.ty]
    return z3.And(lo <= v.term, v.term <= hi)


class Verifier:
    def __init__(self, program: Program, timeout_ms=3000, max_paths=1024):
        require(
            type(timeout_ms) is int and timeout_ms > 0,
            "timeout must be a positive integer",
        )
        require(type(max_paths) is int and max_paths > 0, "max paths must be positive")
        self.program = program
        self.timeout_ms = timeout_ms
        self.max_paths = max_paths
        self.obligations: list[Obligation] = []
        self.counter = 0
        self.function = ""
        self.f: Function | None = None
        self.entry_measure = None

    def fresh(self, ty, label):
        self.counter += 1
        return val(ty, z3.Const(f"p_{self.function}_{self.counter}_{label}", sort(ty)))

    def check(self, state, extra, expected, kind, node):
        serializer = z3.Solver()
        serializer.add(*state.facts, *extra)
        # Preserve the original source-derived query for independent replay and
        # Lean checking. Solve this exact text in an isolated Z3 context.
        query = serializer.sexpr() + "\n(check-sat)\n"
        solver = query_solver(query, self.timeout_ms)
        status = solver.check()
        text_status = str(status)
        model = (
            str(solver.model()) if status == z3.sat and expected == "unsat" else None
        )
        ob = Obligation(
            self.function,
            kind,
            getattr(node, "lineno", 0),
            expected,
            text_status,
            query,
            hashlib.sha256(query.encode()).hexdigest(),
            model,
        )
        self.obligations.append(ob)
        if text_status != expected:
            raise VerificationFailure(
                ob, solver.reason_unknown() if status == z3.unknown else None
            )
        return ob

    def prove(self, state, goal, kind, node):
        require(z3.is_bool(goal), "internal proof goal must be bool", node)
        self.check(state, [z3.Not(goal)], "unsat", kind, node)

    def coerce(self, v, ty, s, node, kind="refinement range"):
        term = expect(v, ty, node)
        out = val(ty, term)
        fact = range_fact(out)
        if fact is not None:
            self.prove(s, fact, f"{kind}: {ty} range", node)
            s.facts.append(fact)
        return out

    def assume_range(self, s, v):
        fact = range_fact(v)
        if fact is not None:
            s.facts.append(fact)

    def index(self, seq, i, s, node, safety=True, label="sequence index in bounds"):
        length = z3.Length(seq)
        if safety:
            self.prove(s, z3.And(-length <= i, i < length), label, node)
        return z3.If(i < 0, i + length, i)

    def guarded(self, node, state, guard, mode, safety=True):
        sub = state.fork(guard)
        result = self.expr(node, sub, mode, safety)
        extra = sub.facts[len(state.facts) + 1 :]
        if extra:
            # A call on a short-circuited branch is not evaluated otherwise.
            state.facts.append(z3.Implies(guard, z3.And(*extra)))
        return result

    def binop(self, op, left, right, state, node, safety):
        if isinstance(op, ast.Add) and left.ty == right.ty and left.ty in (SEQ, LIST):
            return val(left.ty, z3.Concat(left.term, right.term))
        x, y = expect(left, INT, node), expect(right, INT, node)
        if isinstance(op, ast.Add):
            return val(INT, x + y)
        if isinstance(op, ast.Sub):
            return val(INT, x - y)
        if isinstance(op, ast.Mult):
            return val(INT, x * y)
        if isinstance(op, (ast.FloorDiv, ast.Mod)):
            if safety:
                self.prove(
                    state, y != 0, "nonzero divisor (division/modulo safety)", node
                )
            # SMT integer division is floor for positive divisor; transform the
            # negative branch to a positive denominator to match Python exactly.
            quotient = z3.If(y > 0, x / y, (-x) / (-y))
            return val(
                INT, quotient if isinstance(op, ast.FloorDiv) else x - y * quotient
            )
        raise PrattleError("unsupported binary operation")

    def compare(self, op, left, right, node):
        require(
            (left.ty == right.ty or (left.ty in NUMERIC and right.ty in NUMERIC)),
            f"comparison requires matching types: {left.ty} and {right.ty}",
            node,
        )
        x, y = left.term, right.term
        if isinstance(op, ast.Eq):
            return x == y
        if isinstance(op, ast.NotEq):
            return x != y
        expect(left, INT, node)
        if isinstance(op, ast.Lt):
            return x < y
        if isinstance(op, ast.LtE):
            return x <= y
        if isinstance(op, ast.Gt):
            return x > y
        if isinstance(op, ast.GtE):
            return x >= y
        raise PrattleError("unsupported comparison")

    def expr(self, n, s, mode="code", safety=True):
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return val(BOOL, z3.BoolVal(n.value))
            return val(INT, z3.IntVal(n.value))
        if isinstance(n, ast.Name):
            require(n.id in s.env, f"undefined or uninitialized name {n.id!r}", n)
            return s.env[n.id]
        if isinstance(n, (ast.Tuple, ast.List)):
            ty = SEQ if isinstance(n, ast.Tuple) else LIST
            parts = [
                z3.Unit(expect(self.expr(e, s, mode, safety), INT, e)) for e in n.elts
            ]
            if not parts:
                return val(ty, z3.Empty(sort(SEQ)))
            return val(ty, parts[0] if len(parts) == 1 else z3.Concat(*parts))
        if isinstance(n, ast.UnaryOp):
            v = self.expr(n.operand, s, mode, safety)
            if isinstance(n.op, ast.Not):
                return val(BOOL, z3.Not(expect(v, BOOL, n)))
            x = expect(v, INT, n)
            return val(INT, -x if isinstance(n.op, ast.USub) else x)
        if isinstance(n, ast.BinOp):
            left = self.expr(n.left, s, mode, safety)
            right = self.expr(n.right, s, mode, safety)
            return self.binop(n.op, left, right, s, n, safety)
        if isinstance(n, ast.BoolOp):
            result = expect(self.expr(n.values[0], s, mode, safety), BOOL, n.values[0])
            for e in n.values[1:]:
                guard = result if isinstance(n.op, ast.And) else z3.Not(result)
                right = expect(self.guarded(e, s, guard, mode, safety), BOOL, e)
                result = (
                    z3.And(result, right)
                    if isinstance(n.op, ast.And)
                    else z3.Or(result, right)
                )
            return val(BOOL, result)
        if isinstance(n, ast.Compare):
            left = self.expr(n.left, s, mode, safety)
            result = z3.BoolVal(True)
            for op, comparator in zip(n.ops, n.comparators):
                right = self.guarded(comparator, s, result, mode, safety)
                result = z3.And(result, self.compare(op, left, right, n))
                left = right
            return val(BOOL, result)
        if isinstance(n, ast.IfExp):
            cond = expect(self.expr(n.test, s, mode, safety), BOOL, n.test)
            a = self.guarded(n.body, s, cond, mode, safety)
            b = self.guarded(n.orelse, s, z3.Not(cond), mode, safety)
            require(
                (a.ty == b.ty or (a.ty in NUMERIC and b.ty in NUMERIC)),
                "conditional expression branches must have the same type",
                n,
            )
            return val(INT if a.ty in NUMERIC else a.ty, z3.If(cond, a.term, b.term))
        if isinstance(n, ast.Subscript):
            seq = seqterm(self.expr(n.value, s, mode, safety), n.value)
            i = expect(self.expr(n.slice, s, mode, safety), INT, n.slice)
            i = self.index(seq, i, s, n, safety)
            return val(INT, seq[i])
        if isinstance(n, ast.Call):
            name = n.func.id
            if name == "old":
                arg = n.args[0].id
                require(
                    arg in s.old, f"old only refers to an input parameter: {arg!r}", n
                )
                return s.old[arg]
            if name in ("forall", "exists"):
                binder = n.args[0].id
                lo = expect(self.expr(n.args[1], s, mode, safety), INT, n.args[1])
                hi = expect(self.expr(n.args[2], s, mode, safety), INT, n.args[2])
                v = self.fresh(INT, binder)
                guard = z3.And(lo <= v.term, v.term < hi)
                inner = s.fork(guard)
                inner.env[binder] = v
                predicate = expect(
                    self.expr(n.args[3], inner, mode, safety), BOOL, n.args[3]
                )
                if name == "forall":
                    return val(BOOL, z3.ForAll([v.term], z3.Implies(guard, predicate)))
                return val(BOOL, z3.Exists([v.term], z3.And(guard, predicate)))
            args = [self.expr(a, s, mode, safety) for a in n.args]
            if name == "len":
                require(len(args) == 1, "len requires one sequence", n)
                return val(INT, z3.Length(seqterm(args[0], n)))
            if name in ("list", "tuple"):
                require(len(args) == 1, f"{name} requires a single sequence", n)
                return val(LIST if name == "list" else SEQ, seqterm(args[0], n))
            if name == "abs":
                require(len(args) == 1, "abs requires one integer", n)
                x = expect(args[0], INT, n)
                return val(INT, z3.If(x >= 0, x, -x))
            if name in ("min", "max"):
                require(len(args) == 2, f"{name} requires two integers", n)
                x, y = [expect(v, INT, n) for v in args]
                return val(INT, z3.If(x <= y if name == "min" else x >= y, x, y))
            return self.call(name, args, s, n)
        raise PrattleError(f"internal unsupported expression {type(n).__name__}")

    def call(self, name, args, s, n):
        callee = self.program.functions[name]
        require(len(args) == len(callee.params), f"wrong arity for {name}", n)
        env = {}
        for (p, ty), v in zip(callee.params.items(), args):
            env[p] = self.coerce(v, ty, s, n, f"call {name} argument {p}")
        cs = State(env, list(s.facts), dict(env))
        for e in callee.requires:
            c = expect(self.expr(e, cs, "requires"), BOOL, e)
            self.prove(cs, c, f"call {name}: requires", n)
            cs.facts.append(c)
        if name == self.function:
            require(
                callee.decrease is not None and self.entry_measure is not None,
                "recursive call needs a proven measure",
                n,
            )
            new = expect(self.expr(callee.decrease, cs, "proof"), INT, n)
            self.prove(cs, new >= 0, "recursive measure nonnegative", n)
            self.prove(
                cs, new < self.entry_measure, "recursive measure strictly decreases", n
            )
        result = self.fresh(callee.ret, f"call_{name}")
        self.assume_range(cs, result)
        cs.env["result"] = result
        # Nonrecursive callees have been verified; a self-call is justified by
        # the checked natural decreasing measure (well-founded induction).
        for e in callee.ensures:
            c = expect(self.expr(e, cs, "ensures", safety=False), BOOL, e)
            cs.facts.append(c)
        s.facts.extend(cs.facts[len(s.facts) :])
        return result

    def invariant(self, exprs, s, kind, proof=True):
        for e in exprs:
            c = expect(self.expr(e, s, "proof"), BOOL, e)
            if proof:
                self.prove(s, c, kind, e)
            s.facts.append(c)

    def statements(self, body, states):
        for node in body:
            if not states or not any(s.flow == "normal" for s in states):
                raise PrattleError(
                    f"line {node.lineno}: unreachable statement after unconditional transfer"
                )
            new = []
            for s in states:
                if s.flow != "normal":
                    new.append(s)
                else:
                    new.extend(self.statement(node, s))
                require(
                    len(new) <= self.max_paths, "symbolic path limit exceeded", node
                )
            states = new
        return states

    def statement(self, n, s):
        f = self.f
        assert f is not None
        if isinstance(n, ast.AnnAssign):
            name = n.target.id
            s.env[name] = self.coerce(self.expr(n.value, s), f.locals[name], s, n)
        elif isinstance(n, ast.Assign):
            v = self.expr(n.value, s)
            target = n.targets[0]
            if isinstance(target, ast.Subscript):
                name = target.value.id
                require(name in s.env, "assignment to uninitialized list", n)
                seq = expect(s.env[name], LIST, n)
                index = expect(self.expr(target.slice, s), INT, n)
                index = self.index(seq, index, s, n)
                item = expect(v, INT, n)
                s.env[name] = val(
                    LIST,
                    z3.Concat(
                        z3.SubSeq(seq, 0, index),
                        z3.Unit(item),
                        z3.SubSeq(seq, index + 1, z3.Length(seq) - index - 1),
                    ),
                )
            else:
                name = target.id
                require(name in s.env, "assignment to uninitialized local", n)
                s.env[name] = self.coerce(v, f.locals[name], s, n)
        elif isinstance(n, ast.AugAssign):
            name = n.target.id
            require(name in s.env, "augmented assignment to uninitialized local", n)
            right = self.expr(n.value, s)
            v = self.binop(n.op, s.env[name], right, s, n, True)
            s.env[name] = self.coerce(v, f.locals[name], s, n)
        elif isinstance(n, ast.If):
            cond = expect(self.expr(n.test, s), BOOL, n.test)
            return self.statements(n.body, [s.fork(cond)]) + self.statements(
                n.orelse, [s.fork(z3.Not(cond))]
            )
        elif isinstance(n, ast.While):
            return self.loop(n, s)
        elif isinstance(n, ast.For):
            return self.range_loop(n, s)
        elif isinstance(n, ast.Break):
            s.flow = "break"
        elif isinstance(n, ast.Continue):
            s.flow = "continue"
        elif isinstance(n, ast.Return):
            result = self.coerce(self.expr(n.value, s), f.ret, s, n, "return")
            rs = State({**s.old, "result": result}, list(s.facts), dict(s.old))
            for e in f.ensures:
                goal = expect(self.expr(e, rs, "ensures"), BOOL, e)
                self.prove(rs, goal, "ensures", n)
                rs.facts.append(goal)
            return []
        elif isinstance(n, ast.Assert) or marker(n, {"prove"}):
            e = n.test if isinstance(n, ast.Assert) else single_argument(n.value)
            c = expect(self.expr(e, s, "proof"), BOOL, e)
            self.prove(s, c, "assert/prove", n)
            s.facts.append(c)
        elif mutation := list_mutation(n):
            name, op, args = mutation
            require(name in s.env, "mutation of uninitialized list", n)
            seq = expect(s.env[name], LIST, n)
            if op == "append":
                v = expect(self.expr(args[0], s), INT, n)
                term = z3.Concat(seq, z3.Unit(v))
            else:
                self.prove(s, z3.Length(seq) > 0, "pop requires nonempty owned list", n)
                term = z3.SubSeq(seq, 0, z3.Length(seq) - 1)
            s.env[name] = val(LIST, term)
        elif isinstance(n, ast.Pass):
            pass
        else:
            raise PrattleError(f"internal unsupported statement {type(n).__name__}")
        return [s]

    def modified(self, n):
        modified = set()
        for sub in ast.walk(n):
            if isinstance(sub, ast.Assign):
                target = sub.targets[0]
                modified.add(
                    target.id if isinstance(target, ast.Name) else target.value.id
                )
            elif isinstance(sub, ast.AugAssign):
                modified.add(sub.target.id)
            elif mutation := list_mutation(sub):
                modified.add(mutation[0])
        return modified

    def havoc(self, n, s):
        head = s.fork()
        for name in sorted(self.modified(n)):
            require(name in head.env, f"loop modifies uninitialized local {name!r}", n)
            v = self.fresh(head.env[name].ty, f"loop_{name}")
            head.env[name] = v
            self.assume_range(head, v)
        return head

    def loop(self, n, s):
        inv, dec, body = loop_parts(n)
        self.invariant(inv, s, "loop invariant initiation")
        head = self.havoc(n, s)
        self.invariant(inv, head, "loop invariant definedness", proof=False)
        condition = expect(self.expr(n.test, head), BOOL, n.test)
        step = head.fork(condition)
        old_measure = expect(self.expr(dec, step, "proof"), INT, dec)
        self.prove(step, old_measure >= 0, "loop measure nonnegative", dec)
        exits = [head.fork(z3.Not(condition))]
        for back in self.statements(body, [step]):
            if back.flow == "break":
                back.flow = "normal"
                exits.append(back)
                continue
            back.flow = "normal"
            self.invariant(inv, back, "loop invariant preservation")
            new_measure = expect(self.expr(dec, back, "proof"), INT, dec)
            self.prove(
                back, new_measure < old_measure, "loop measure strictly decreases", dec
            )
        return exits

    def range_loop(self, n, s):
        inv, _, body = loop_parts(n)
        bounds = [expect(self.expr(e, s), INT, e) for e in n.iter.args[:2]]
        start, stop = (z3.IntVal(0), bounds[0]) if len(bounds) == 1 else bounds
        stride = literal_step(n.iter.args[2]) if len(n.iter.args) == 3 else 1
        # Compute the exact number of iterations from immutable evaluated bounds.
        # The ghost cursor's final value is start + stride*count, which may
        # overshoot stop. range never writes the user-visible index after exit.
        distance = stop - start if stride > 0 else start - stop
        width = abs(stride)
        positive_count = distance if width == 1 else (distance + width - 1) / width
        count = z3.If(distance > 0, positive_count, 0)
        index = n.target.id
        initial = s.fork()
        initial.env[index] = val(INT, start)
        self.invariant(inv, initial, "range invariant initiation")
        head = self.havoc(n, initial)
        k = self.fresh(INT, f"range_iteration_{index}")
        cursor = start + stride * k.term
        head.env[index] = val(INT, cursor)
        head.facts.append(z3.And(0 <= k.term, k.term <= count))
        self.invariant(inv, head, "range invariant definedness", proof=False)
        active = k.term < count
        exits = [head.fork(z3.Not(active))]
        for back in self.statements(body, [head.fork(active)]):
            if back.flow == "break":
                back.flow = "normal"
                exits.append(back)
                continue
            back.flow = "normal"
            back.env[index] = val(INT, start + stride * (k.term + 1))
            self.prove(back, k.term + 1 <= count, "range structural advance", n)
            self.invariant(inv, back, "range invariant preservation")
        for ex in exits:
            del ex.env[index]
        return exits

    def verify(self):
        for name in self.program.order:
            self.function = name
            self.f = f = self.program.functions[name]
            self.entry_measure = None
            env = {p: self.fresh(ty, p) for p, ty in f.params.items()}
            s = State(dict(env), [], dict(env))
            for v in env.values():
                self.assume_range(s, v)
            for e in f.requires:
                c = expect(self.expr(e, s, "requires"), BOOL, e)
                s.facts.append(c)
            self.check(s, [], "sat", "precondition consistency", f.node)
            if f.decrease is not None:
                self.entry_measure = expect(
                    self.expr(f.decrease, s, "proof"), INT, f.decrease
                )
                self.prove(
                    s,
                    self.entry_measure >= 0,
                    "recursive entry measure nonnegative",
                    f.decrease,
                )
            states = self.statements(f.node.body, [s])
            for end in states:
                require(end.flow == "normal", "unhandled loop control", f.node)
                self.prove(end, z3.BoolVal(False), "no implicit fallthrough", f.node)
        return self.obligations
