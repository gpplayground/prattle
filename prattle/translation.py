"""Independent structural validation of source-to-Python translation.

Does not invoke the emitter or its body-erasure algorithm. The validator
reparses output, checks the exact permitted runtime guards against the source
contracts, and walks source/output statement pairs. The guard templates and
quantifier translation are checked independently here. CPython compilation
itself remains in the trusted computing base.
"""

from __future__ import annotations

import ast
import copy

from .compiler import emit_pyc
from .errors import require
from .frontend import BOOL, BOUNDS, INT, NUMERIC, loop_parts, marker


def canonical(n):
    return ast.dump(n, include_attributes=False)


def same(a, b):
    return canonical(a) == canonical(b)


def expected_contract(n):
    # Independent replacement by walking child fields (not NodeTransformer).
    if (
        isinstance(n, ast.Call)
        and isinstance(n.func, ast.Name)
        and n.func.id in ("forall", "exists")
    ):
        binder, lo, hi, pred = n.args
        # Build a reference template using Python's own parser.
        result = ast.parse(
            f"{'all' if n.func.id == 'forall' else 'any'}("
            f"0 for {binder.id} in range(0, 0))",
            mode="eval",
        ).body
        gen = result.args[0]
        gen.elt = expected_contract(pred)
        gen.generators[0].iter.args = [expected_contract(lo), expected_contract(hi)]
        return result
    values = {}
    for name, child in ast.iter_fields(n):
        if isinstance(child, ast.AST):
            values[name] = expected_contract(child)
        elif isinstance(child, list):
            values[name] = [
                expected_contract(x) if isinstance(x, ast.AST) else x for x in child
            ]
        else:
            values[name] = child
    return type(n)(**values)


def validate_guard(actual, typ, parameter):
    if typ in NUMERIC or typ == BOOL:
        ref = ast.parse(
            f"if type({parameter}) is not {INT if typ in NUMERIC else BOOL}:\n"
            f"    raise TypeError({('Prattle: parameter ' + parameter + ' must be ' + typ)!r})"
        ).body[0]
    else:
        ref = ast.parse(
            f"if type({parameter}) is not tuple or not all(type(__prattle_element) is int "
            f"for __prattle_element in {parameter}):\n"
            f"    raise TypeError({('Prattle: parameter ' + parameter + ' must be ' + typ)!r})"
        ).body[0]
    require(
        same(actual, ref),
        f"translation validation: parameter guard changed for {parameter}",
    )


def validate_bound(actual, typ, parameter):
    lo, hi = BOUNDS[typ]
    ref = ast.parse(
        f"if not {lo} <= {parameter} <= {hi}:\n    raise ValueError({('Prattle: parameter ' + parameter + ' outside ' + typ + ' range')!r})"
    ).body[0]
    require(
        same(actual, ref),
        f"translation validation: range guard changed for {parameter}",
    )


def normalized_annotation(a):
    return (
        ast.parse("int", mode="eval").body
        if isinstance(a, ast.Name) and a.id in BOUNDS
        else a
    )


def validate_requires(actual, expr, fn, index):
    ref = ast.parse(
        f"if not True:\n    raise ValueError({f'Prattle: {fn} precondition {index} failed'!r})"
    ).body[0]
    ref.test.operand = expected_contract(expr)
    require(
        same(actual, ref),
        f"translation validation: precondition guard changed for {fn}",
    )


def validate_block(source, target, *, pass_if_empty=False):
    executable = [
        s for s in source if not isinstance(s, ast.Assert) and not marker(s, {"prove"})
    ]
    if not executable and pass_if_empty:
        require(
            len(target) == 1 and isinstance(target[0], ast.Pass),
            "translation validation: expected a placeholder pass",
        )
        return
    require(
        len(executable) == len(target),
        "translation validation: changed statement count",
    )
    for s, t in zip(executable, target):
        if isinstance(s, ast.If):
            require(
                isinstance(t, ast.If) and same(s.test, t.test),
                "translation validation: changed if condition",
            )
            validate_block(s.body, t.body, pass_if_empty=True)
            validate_block(s.orelse, t.orelse)
        elif isinstance(s, ast.While):
            require(
                isinstance(t, ast.While) and not t.orelse and same(s.test, t.test),
                "translation validation: changed while condition",
            )
            _, _, work = loop_parts(s)
            validate_block(work, t.body, pass_if_empty=True)
        elif isinstance(s, ast.For):
            require(
                isinstance(t, ast.For)
                and not t.orelse
                and same(s.target, t.target)
                and same(s.iter, t.iter),
                "translation validation: changed range-for structure",
            )
            _, _, work = loop_parts(s)
            validate_block(work, t.body, pass_if_empty=True)
        elif isinstance(s, ast.AnnAssign):
            ref = copy.deepcopy(s)
            ref.annotation = normalized_annotation(ref.annotation)
            require(same(ref, t), "translation validation: changed local declaration")
        else:
            require(
                same(s, t),
                f"translation validation: changed executable statement at line {s.lineno}",
            )


def validate_python(program, python_source):
    try:
        tree = ast.parse(python_source, mode="exec")
    except SyntaxError as e:
        raise ValueError(f"generated Python is invalid: {e}") from e
    require(
        len(tree.body) == len(program.functions),
        "translation validation: changed module contents",
    )
    for f, n in zip(program.functions.values(), tree.body):
        s = f.node
        args = copy.deepcopy(s.args)
        for a in args.args:
            a.annotation = normalized_annotation(a.annotation)
        require(
            isinstance(n, ast.FunctionDef)
            and n.name == s.name
            and not n.decorator_list
            and same(args, n.args)
            and same(normalized_annotation(s.returns), n.returns)
            and not getattr(n, "type_params", [])
            and not n.type_comment,
            "translation validation: changed function signature",
        )
        k = (
            len(f.params)
            + sum(t in BOUNDS for t in f.params.values())
            + len(f.requires)
        )
        require(len(n.body) >= k, "translation validation: missing runtime guards")
        i = 0
        for name, typ in f.params.items():
            validate_guard(n.body[i], typ, name)
            i += 1
            if typ in BOUNDS:
                validate_bound(n.body[i], typ, name)
                i += 1
        for j, e in enumerate(f.requires, 1):
            validate_requires(n.body[i], e, s.name, j)
            i += 1
        validate_block(s.body, n.body[k:], pass_if_empty=True)


def validate_pyc(python_source, bytecode):
    # Do not unmarshal/execute an untrusted supplied artifact. Verify equality
    # to a newly compiled artifact under this exact CPython version.
    require(
        bytecode == emit_pyc(python_source),
        "translation validation: CPython artifact differs",
    )
