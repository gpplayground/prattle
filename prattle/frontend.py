"""Closed grammar and ownership/typing declarations. Source is never executed."""

from __future__ import annotations

import ast
import re
from dataclasses import dataclass, field

from .errors import PrattleError, require

INT = "int"
BOOL = "bool"
SEQ = "tuple[int, ...]"
LIST = "list[int]"
BOUNDS = {
    f"{s}{n}": (-(1 << (n - 1)), (1 << (n - 1)) - 1) if s == "i" else (0, (1 << n) - 1)
    for s in ("i", "u")
    for n in (8, 16, 32, 64)
}
NUMERIC = {INT, *BOUNDS}
TYPES = (*NUMERIC, BOOL, SEQ, LIST)
BUILTINS = {"len", "abs", "min", "max", "tuple", "list"}
SPEC_CALLS = {"forall", "exists", "old"}
MARKERS = {"requires", "ensures", "invariant", "decreases", "prove"}
RESERVED = (
    BUILTINS
    | SPEC_CALLS
    | MARKERS
    | NUMERIC
    | {
        "bool",
        "result",
        "type",
        "all",
        "any",
        "range",
        "ValueError",
        "TypeError",
        "True",
        "False",
        "None",
        "builtins",
    }
)


def identifier(name, node):
    require(
        re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) is not None
        and name not in RESERVED,
        f"reserved or unsupported identifier {name!r}",
        node,
    )


def type_of(node):
    if isinstance(node, ast.Name) and node.id in (*NUMERIC, BOOL):
        return node.id
    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
        if (
            node.value.id == "list"
            and isinstance(node.slice, ast.Name)
            and node.slice.id == "int"
        ):
            return LIST
        if (
            node.value.id == "tuple"
            and isinstance(node.slice, ast.Tuple)
            and len(node.slice.elts) == 2
            and isinstance(node.slice.elts[0], ast.Name)
            and node.slice.elts[0].id == "int"
            and isinstance(node.slice.elts[1], ast.Constant)
            and node.slice.elts[1].value is Ellipsis
        ):
            return SEQ
    raise PrattleError(
        f"line {getattr(node, 'lineno', '?')}: expected int, bool, i/u8/16/32/64, tuple[int, ...] or local list[int]"
    )


@dataclass
class Function:
    node: ast.FunctionDef
    params: dict[str, str]
    ret: str
    locals: dict[str, str]
    requires: list[ast.expr]
    ensures: list[ast.expr]
    calls: set[str]
    decrease: ast.expr | None = None
    indices: set[str] = field(default_factory=set)


@dataclass
class Program:
    tree: ast.Module
    functions: dict[str, Function]
    order: list[str]


def marker(stmt, names):
    if (
        isinstance(stmt, ast.Expr)
        and isinstance(stmt.value, ast.Call)
        and isinstance(stmt.value.func, ast.Name)
        and stmt.value.func.id in names
    ):
        return stmt.value
    return None


def single_argument(call):
    require(
        len(call.args) == 1 and not call.keywords,
        "expected exactly one positional argument",
        call,
    )
    return call.args[0]


def loop_parts(node):
    """While requires a variant; range-for has a structural integer variant."""
    inv = []
    i = 0
    while i < len(node.body) and (call := marker(node.body[i], {"invariant"})):
        inv.append(single_argument(call))
        i += 1
    dec = None
    if isinstance(node, ast.While):
        require(inv, "while must begin with invariant(...)", node)
        require(i < len(node.body), "while requires decreases(...)", node)
        call = marker(node.body[i], {"decreases"})
        require(
            call is not None, "invariant(s) must be followed by decreases(...)", node
        )
        dec = single_argument(call)
        i += 1
    body = node.body[i:]
    require(body, "loop must have a body after proof markers", node)
    return inv, dec, body


BINOPS = (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)
CMP = (ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE)


def check_expr(node, calls, functions, mode="code"):
    if isinstance(node, ast.Constant):
        require(
            type(node.value) in (int, bool),
            "only integer and bool literals are allowed",
            node,
        )
    elif isinstance(node, ast.Name):
        if node.id == "result":
            require(mode == "ensures", "result is only allowed in ensures", node)
        else:
            identifier(node.id, node)
    elif isinstance(node, (ast.Tuple, ast.List)):
        for e in node.elts:
            check_expr(e, calls, functions, mode)
    elif isinstance(node, ast.UnaryOp):
        require(
            isinstance(node.op, (ast.UAdd, ast.USub, ast.Not)),
            "unsupported unary operator",
            node,
        )
        check_expr(node.operand, calls, functions, mode)
    elif isinstance(node, ast.BinOp):
        require(isinstance(node.op, BINOPS), "unsupported binary operator", node)
        check_expr(node.left, calls, functions, mode)
        check_expr(node.right, calls, functions, mode)
    elif isinstance(node, ast.BoolOp):
        require(
            isinstance(node.op, (ast.And, ast.Or)), "unsupported boolean operator", node
        )
        for v in node.values:
            check_expr(v, calls, functions, mode)
    elif isinstance(node, ast.Compare):
        require(
            all(isinstance(op, CMP) for op in node.ops), "unsupported comparison", node
        )
        for v in [node.left, *node.comparators]:
            check_expr(v, calls, functions, mode)
    elif isinstance(node, ast.IfExp):
        for v in (node.test, node.body, node.orelse):
            check_expr(v, calls, functions, mode)
    elif isinstance(node, ast.Subscript):
        check_expr(node.value, calls, functions, mode)
        check_expr(node.slice, calls, functions, mode)
    elif isinstance(node, ast.Call):
        require(
            isinstance(node.func, ast.Name) and not node.keywords,
            "only direct positional calls are allowed",
            node,
        )
        name = node.func.id
        if name in SPEC_CALLS:
            require(
                mode != "code", f"{name} is only allowed in proof expressions", node
            )
            if name == "old":
                require(
                    mode == "ensures"
                    and len(node.args) == 1
                    and isinstance(node.args[0], ast.Name),
                    "old(parameter) is allowed only in ensures",
                    node,
                )
                identifier(node.args[0].id, node.args[0])
                return
            require(
                len(node.args) == 4 and isinstance(node.args[0], ast.Name),
                f"{name}(binder, lower, upper, predicate) expected",
                node,
            )
            identifier(node.args[0].id, node.args[0])
            for v in node.args[1:]:
                check_expr(v, calls, functions, mode)
            return
        if name not in BUILTINS:
            require(mode == "code", "contracts/proofs cannot call user functions", node)
            require(name in functions, f"unknown function {name!r}", node)
            calls.add(name)
        for v in node.args:
            check_expr(v, calls, functions, mode)
    else:
        require(False, f"unsupported expression: {type(node).__name__}", node)


def fresh_list(n):
    return isinstance(n, ast.List) or (
        isinstance(n, ast.Call)
        and isinstance(n.func, ast.Name)
        and n.func.id == "list"
        and not n.keywords
    )


def list_mutation(stmt):
    """Return (local, method, args) for the only admitted mutable methods."""
    if (
        isinstance(stmt, ast.Expr)
        and isinstance(stmt.value, ast.Call)
        and isinstance(stmt.value.func, ast.Attribute)
        and isinstance(stmt.value.func.value, ast.Name)
        and stmt.value.func.attr in ("append", "pop")
    ):
        c = stmt.value
        require(
            not c.keywords and len(c.args) == (1 if c.func.attr == "append" else 0),
            "append(value) or pop() statement required",
            stmt,
        )
        return c.func.value.id, c.func.attr, c.args
    return None


def literal_step(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        step = node.value
    elif (
        isinstance(node, ast.UnaryOp)
        and isinstance(node.op, (ast.USub, ast.UAdd))
        and isinstance(node.operand, ast.Constant)
        and type(node.operand.value) is int
    ):
        step = (
            -node.operand.value if isinstance(node.op, ast.USub) else node.operand.value
        )
    else:
        raise PrattleError(
            f"line {getattr(node, 'lineno', '?')}: range step must be a nonzero integer literal"
        )
    require(step != 0, "range step must be nonzero", node)
    return step


def check_block(body, f, functions, top=False, loop_depth=0):
    for s in body:
        if isinstance(s, ast.AnnAssign):
            require(
                top
                and s.simple == 1
                and isinstance(s.target, ast.Name)
                and s.value is not None,
                "local declaration must be an initialized name at function-body level",
                s,
            )
            name = s.target.id
            identifier(name, s)
            require(
                name not in f.params
                and name not in f.locals
                and name not in f.indices
                and name not in functions,
                f"duplicate or shadowing declaration {name!r}",
                s,
            )
            ty = type_of(s.annotation)
            f.locals[name] = ty
            if ty == LIST:
                require(
                    fresh_list(s.value),
                    "owned list must originate from a fresh list literal or list(copy)",
                    s,
                )
            check_expr(s.value, f.calls, functions)
        elif isinstance(s, (ast.Assign, ast.AugAssign)):
            if isinstance(s, ast.Assign):
                require(
                    len(s.targets) == 1, "assignment target must be one local name", s
                )
                target = s.targets[0]
                if isinstance(target, ast.Subscript):
                    require(
                        isinstance(target.value, ast.Name)
                        and f.locals.get(target.value.id) == LIST,
                        "indexed assignment requires an owned local list; immutable assignment target",
                        s,
                    )
                    check_expr(target.slice, f.calls, functions)
                    check_expr(s.value, f.calls, functions)
                    continue
                require(
                    isinstance(target, ast.Name),
                    "assignment target must be one local name",
                    s,
                )
            else:
                require(
                    isinstance(s.target, ast.Name) and isinstance(s.op, BINOPS),
                    "unsupported augmented assignment",
                    s,
                )
                target = s.target
            require(
                target.id in f.locals
                and target.id not in f.params
                and target.id not in f.indices,
                f"assignment to undeclared or immutable name {target.id!r}",
                s,
            )
            if f.locals[target.id] == LIST:
                require(
                    isinstance(s, ast.Assign) and fresh_list(s.value),
                    "owned list assignment requires a fresh copy; aliasing and list += forbidden",
                    s,
                )
            check_expr(s.value, f.calls, functions)
        elif isinstance(s, ast.If):
            check_expr(s.test, f.calls, functions)
            check_block(s.body, f, functions, loop_depth=loop_depth)
            check_block(s.orelse, f, functions, loop_depth=loop_depth)
        elif isinstance(s, (ast.While, ast.For)):
            require(not s.orelse, "loop-else is not supported", s)
            if isinstance(s, ast.While):
                check_expr(s.test, f.calls, functions)
            else:
                require(
                    isinstance(s.target, ast.Name),
                    "range-for requires a fresh index name",
                    s,
                )
                idx = s.target.id
                identifier(idx, s)
                require(
                    idx not in f.params
                    and idx not in f.locals
                    and idx not in f.indices
                    and idx not in functions,
                    "range-for index must be unique and cannot shadow",
                    s,
                )
                f.indices.add(idx)
                it = s.iter
                require(
                    isinstance(it, ast.Call)
                    and isinstance(it.func, ast.Name)
                    and it.func.id == "range"
                    and not it.keywords
                    and len(it.args) in (1, 2, 3),
                    "only range(stop), range(start, stop), and range(start, stop, literal_step) are supported",
                    s,
                )
                if len(it.args) == 3:
                    literal_step(it.args[2])
                for e in it.args:
                    check_expr(e, f.calls, functions)
            inv, dec, work = loop_parts(s)
            for e in inv:
                check_expr(e, f.calls, functions, "proof")
            if dec is not None:
                check_expr(dec, f.calls, functions, "proof")
            check_block(work, f, functions, loop_depth=loop_depth + 1)
        elif isinstance(s, (ast.Break, ast.Continue)):
            require(loop_depth > 0, "break/continue must occur inside a loop", s)
        elif isinstance(s, ast.Return):
            require(s.value is not None, "return must have a value", s)
            check_expr(s.value, f.calls, functions)
        elif isinstance(s, ast.Assert):
            require(s.msg is None, "assert messages are not supported", s)
            check_expr(s.test, f.calls, functions, "proof")
        elif call := marker(s, {"prove"}):
            check_expr(single_argument(call), f.calls, functions, "proof")
        elif mutation := list_mutation(s):
            name, _, args = mutation
            require(
                f.locals.get(name) == LIST, "mutation requires an owned local list", s
            )
            for e in args:
                check_expr(e, f.calls, functions)
        elif isinstance(s, ast.Pass):
            pass
        else:
            require(False, f"unsupported statement: {type(s).__name__}", s)


def parse(source: str) -> Program:
    try:
        tree = ast.parse(source, filename="<prattle>", mode="exec")
    except SyntaxError as e:
        raise PrattleError(f"line {e.lineno}: {e.msg}") from e
    require(tree.body, "a module must contain at least one function")
    functions = {}
    for n in tree.body:
        require(
            isinstance(n, ast.FunctionDef),
            "only top-level function definitions are allowed",
            n,
        )
        identifier(n.name, n)
        require(n.name not in functions, f"duplicate function {n.name!r}", n)
        require(
            not getattr(n, "type_params", []) and not n.type_comment,
            "generic/type comments unsupported",
            n,
        )
        a = n.args
        require(
            not a.posonlyargs
            and not a.kwonlyargs
            and not a.vararg
            and not a.kwarg
            and not a.defaults
            and not a.kw_defaults,
            "only required positional parameters are supported",
            n,
        )
        params = {}
        for p in a.args:
            identifier(p.arg, p)
            require(p.arg not in params, f"duplicate parameter {p.arg!r}", p)
            ty = type_of(p.annotation)
            require(
                ty != LIST, "owned mutable lists cannot escape through parameters", p
            )
            params[p.arg] = ty
        ret = type_of(n.returns)
        require(
            ret != LIST,
            "owned mutable lists cannot escape through return; use tuple(list)",
            n,
        )
        pres = []
        posts = []
        decrease = None
        for d in n.decorator_list:
            require(
                isinstance(d, ast.Call)
                and isinstance(d.func, ast.Name)
                and d.func.id in ("requires", "ensures", "decreases"),
                "only requires/ensures/decreases decorators are allowed",
                d,
            )
            e = single_argument(d)
            if d.func.id == "requires":
                require(
                    not posts and decrease is None,
                    "requires must precede ensures and decreases",
                    d,
                )
                pres.append(e)
            elif d.func.id == "ensures":
                require(decrease is None, "ensures must precede decreases", d)
                posts.append(e)
            else:
                require(
                    decrease is None,
                    "only one recursive decreases measure is supported",
                    d,
                )
                decrease = e
        functions[n.name] = Function(n, params, ret, {}, pres, posts, set(), decrease)
    for f in functions.values():
        for p in f.params:
            require(p not in functions, f"parameter shadows function {p!r}", f.node)
        for e in f.requires:
            check_expr(e, f.calls, functions, "requires")
        for e in f.ensures:
            check_expr(e, f.calls, functions, "ensures")
        if f.decrease is not None:
            check_expr(f.decrease, f.calls, functions, "proof")
        check_block(f.node.body, f, functions, top=True)
    order = []
    active = set()
    visited = set()

    def visit(name):
        require(
            name not in active,
            f"mutually recursive call cycle involving {name!r} is unsupported",
            functions[name].node,
        )
        if name in visited:
            return
        active.add(name)
        for callee in sorted(functions[name].calls):
            if callee == name:
                require(
                    functions[name].decrease is not None,
                    "recursive function requires @decreases(...)",
                    functions[name].node,
                )
            else:
                visit(callee)
        active.remove(name)
        visited.add(name)
        order.append(name)

    for name in functions:
        visit(name)
    return Program(tree, functions, order)
