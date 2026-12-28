"""Contract mutation gate for Prattle: does each contract reject a wrong body?

Originally contributed by sunholo-voight-kampff in PR #4 (MIT).
The structural annotation-integrity check and packaged entry point are additions.

    python scripts/mutation_gate.py tests/contracts/*.json [--timeout-ms 10000] [--json]

Each manifest names a .pr file and a list of body mutants. The gate verifies the
original, applies one mutant at a time, and verifies again. Contracts and proof
annotations are never mutated.

  killed_by_contract  an `ensures` obligation of the mutated function is SAT
  killed_elsewhere    another obligation is SAT (invariant, termination, bounds...);
                      the bug is caught, but this says nothing about the contract
  survived            still verifies: the contract does not exclude this bug
  unknown             solver gave no verdict; never counted as killed
  invalid             edit did not apply once in the body, or did not type-check

The gate passes when nothing survived, was unknown or was invalid, and every
function with an `ensures` has at least one killed_by_contract mutant. A manifest
with "expect": "fail" must fail through a survivor.
"""

import argparse
import ast
import copy
import json
import sys
from pathlib import Path

from .errors import PrattleError
from .toolchain import verify_source
from .verifier import VerificationFailure

GHOST = {"invariant", "decreases", "prove"}


def calls(node, names):
    return any(
        isinstance(n, ast.Call) and getattr(n.func, "id", None) in names
        for n in ast.walk(node)
    )


def functions(source):
    return {f.name: f for f in ast.parse(source).body if isinstance(f, ast.FunctionDef)}


def protected_shape(source, name):
    """Exact structural identity of everything except the named body.

    Preserve each proof annotation, including its location within the
    surrounding control structure. A textual splice that inserts/removes a
    newline, changes indentation, or introduces a proof node is rejected.
    Conservative position matching intentionally rejects moving a proof.
    """
    module = ast.parse(source)
    chosen = [
        f for f in module.body if isinstance(f, ast.FunctionDef) and f.name == name
    ]
    if len(chosen) != 1:
        raise ValueError("mutant must retain exactly one named function")
    f = chosen[0]
    annotations = []

    def visit(node, path):
        if isinstance(node, ast.Assert) or (
            isinstance(node, ast.Expr) and calls(node, GHOST)
        ):
            annotations.append((path, ast.dump(node, include_attributes=False)))
        for field, value in ast.iter_fields(node):
            if isinstance(value, ast.AST):
                visit(value, path + (field,))
            elif isinstance(value, list):
                for i, child in enumerate(value):
                    if isinstance(child, ast.AST):
                        visit(child, path + (field, i))

    visit(f, ())
    header = copy.copy(f)
    header.body = []
    outer = copy.copy(module)
    outer.body = [header if node is f else node for node in module.body]
    return ast.dump(outer, include_attributes=False), annotations


def mutate(source, name, find, replace):
    """Return the edited source, or raise ValueError."""
    f = functions(source).get(name)
    if f is None:
        raise ValueError(f"no function {name}")
    lines = source.splitlines(keepends=True)
    first = f.body[0].lineno - 1
    start = sum(map(len, lines[:first]))
    end = sum(map(len, lines[: f.end_lineno]))
    body = source[start:end]
    if not find or body.count(find) != 1:
        raise ValueError(f"find text occurs {body.count(find)} times in {name}")
    at = start + body.index(find)
    lo = source.count("\n", 0, at) + 1
    hi = lo + find.rstrip("\n").count("\n")
    for n in ast.walk(f):
        ghost = isinstance(n, ast.Assert) or (
            isinstance(n, ast.Expr) and calls(n, GHOST)
        )
        if ghost and n.lineno <= hi and n.end_lineno >= lo:
            raise ValueError("edit touches a proof annotation")
    out = source[:at] + replace + source[at + len(find) :]
    if out == source:
        raise ValueError("edit changes nothing")
    if protected_shape(source, name) != protected_shape(out, name):
        raise ValueError("edit changes contract, proof annotation, or another function")
    if ast.dump(ast.parse(source)) == ast.dump(ast.parse(out)):
        raise ValueError("edit changes no executable syntax")
    return out


def judge(source, m, timeout_ms):
    try:
        mutated = mutate(source, m["function"], m["find"], m["replace"])
        verify_source(mutated, timeout_ms=timeout_ms)
    except VerificationFailure as e:
        ob = e.obligation
        if ob.result != "sat" or ob.expected != "unsat":
            return "unknown", f"{ob.kind}: {ob.result}"
        if ob.function == m["function"] and ob.kind == "ensures":
            return "killed_by_contract", " ".join((ob.model or "").split())
        return "killed_elsewhere", f"{ob.function}: {ob.kind}"
    except (PrattleError, SyntaxError, ValueError) as e:
        return "invalid", str(e)
    return "survived", ""


def run(path, timeout_ms):
    spec = json.loads(path.read_text())
    if not isinstance(spec, dict):
        raise TypeError("manifest must be an object")
    if spec.get("expect", "pass") not in ("pass", "fail"):
        raise ValueError("expect must be pass or fail")
    if not isinstance(spec.get("mutants"), list) or not spec["mutants"]:
        raise ValueError("manifest needs a nonempty mutant list")
    if not isinstance(spec.get("source"), str):
        raise TypeError("manifest requires a relative .pr source")
    rel = Path(spec["source"])
    source_path = (path.parent / rel).resolve()
    if (
        rel.is_absolute()
        or source_path.suffix != ".pr"
        or not source_path.is_relative_to(path.parent.resolve())
    ):
        raise ValueError("manifest source must be a .pr file within its directory")
    keys = ("function", "find", "replace", "bug")
    unique = set()
    for m in spec["mutants"]:
        if not isinstance(m, dict) or not all(
            isinstance(m.get(key), str) for key in keys
        ):
            raise ValueError(
                "every mutant requires function, find, replace, bug strings"
            )
        signature = tuple(m[key] for key in keys[:3])
        if signature in unique:
            raise ValueError("duplicate mutant")
        unique.add(signature)
    source = source_path.read_text()
    verify_source(source, timeout_ms=timeout_ms)  # the original must verify
    results = []
    for m in spec["mutants"]:
        status, detail = judge(source, m, timeout_ms)
        results.append({**m, "status": status, "detail": detail})
    contracted = {
        n
        for n, f in functions(source).items()
        if any(calls(d, {"ensures"}) for d in f.decorator_list)
    }
    pinned = {r["function"] for r in results if r["status"] == "killed_by_contract"}
    statuses = {r["status"] for r in results}
    strong = (
        bool(contracted)
        and not statuses & {"survived", "unknown", "invalid"}
        and contracted <= pinned
    )
    if spec.get("expect") == "fail":
        ok = (
            bool(contracted)
            and "survived" in statuses
            and not statuses & {"unknown", "invalid"}
        )
    else:
        ok = strong
    return {
        "manifest": path.name,
        "expect": spec.get("expect", "pass"),
        "ok": ok,
        "uncovered": sorted(contracted - pinned),
        "mutants": results,
    }


def main():
    p = argparse.ArgumentParser()
    p.add_argument("manifests", nargs="+", type=Path)
    p.add_argument("--timeout-ms", type=int, default=10000)
    p.add_argument("--json", action="store_true")
    a = p.parse_args()
    reports = []
    for path in a.manifests:
        try:
            reports.append(run(path, a.timeout_ms))
        except (
            PrattleError,
            OSError,
            KeyError,
            ValueError,
            TypeError,
            SyntaxError,
        ) as e:
            reports.append({"manifest": path.name, "ok": False, "error": str(e)})
    if a.json:
        print(json.dumps(reports, indent=2))
    else:
        for r in reports:
            print(f"{'ok  ' if r['ok'] else 'FAIL'} {r['manifest']}")
            if "error" in r:
                print(f"       error: {r['error']}")
                continue
            print(f"       expect={r['expect']} uncovered={r['uncovered']}")
            for m in r["mutants"]:
                print(f"       {m['status']:19} {m['function']}: {m['bug']}")
                if m["detail"]:
                    print(f"{'':27} {m['detail'][:110]}")
    return 0 if all(r["ok"] for r in reports) else 1


if __name__ == "__main__":
    sys.exit(main())
