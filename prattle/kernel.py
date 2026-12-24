"""Strict optional Lean-kernel certification for scalar SMT obligations.

Each original UNSAT query becomes a universally quantified Lean theorem
stating that its assertions imply False. Lean elaborates tactics to proof
terms and its kernel checks them. No untrusted proof script is executed:
check regenerates this file from source-derived obligations. Unsupported
theories and failed tactics reject strict builds. VC generation and the
SMT-to-Lean translation remain trusted; CPython remains trusted.
"""

from __future__ import annotations

import re
import shutil
import subprocess
import tempfile
from pathlib import Path

import z3

from .certificates import restrict_query
from .errors import PrattleError, require


def lsort(s):
    if s == z3.IntSort():
        return "Int"
    if s == z3.BoolSort():
        return "Prop"
    raise PrattleError(
        f"kernel mode does not support sort {s}; use SMT mode or simplify the specification"
    )


class Translator:
    def __init__(self, assertions):
        self.constants = {}
        self.qcounter = 0
        for a in assertions:
            self.collect(a)
        self.names = {key: f"v{i}" for i, key in enumerate(sorted(self.constants))}

    def collect(self, e):
        if z3.is_var(e):
            return
        if z3.is_quantifier(e):
            for i in range(e.num_vars()):
                lsort(e.var_sort(i))
            self.collect(e.body())
            return
        lsort(e.sort())
        if z3.is_const(e) and e.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            key = str(e.decl().name())
            prior = self.constants.get(key)
            require(prior is None or prior == e.sort(), "kernel constant sort conflict")
            self.constants[key] = e.sort()
        elif e.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            raise PrattleError("kernel mode does not accept uninterpreted functions")
        for c in e.children():
            self.collect(c)

    def tr(self, e, bound=()):
        if z3.is_var(e):
            idx = z3.get_var_index(e)
            require(idx < len(bound), "invalid kernel bound index")
            return bound[idx]
        if z3.is_quantifier(e):
            names = []
            binds = []
            for i in range(e.num_vars()):
                name = f"q{self.qcounter}"
                self.qcounter += 1
                names.append(name)
                binds.append(f"({name} : {lsort(e.var_sort(i))})")
            require(e.is_forall() or e.is_exists(), "unsupported kernel quantifier")
            quant = "∀" if e.is_forall() else "∃"
            return f"({quant} {' '.join(binds)}, {self.tr(e.body(), tuple(reversed(names)) + bound)})"
        if z3.is_int_value(e):
            return f"({e.as_long()} : Int)"
        if z3.is_true(e):
            return "True"
        if z3.is_false(e):
            return "False"
        k = e.decl().kind()
        if k == z3.Z3_OP_UNINTERPRETED:
            return self.names[str(e.decl().name())]
        a = [self.tr(x, bound) for x in e.children()]

        def join(op, neutral):
            return "(" + f" {op} ".join(a) + ")" if a else neutral

        if k == z3.Z3_OP_AND:
            return join("∧", "True")
        if k == z3.Z3_OP_OR:
            return join("∨", "False")
        if k == z3.Z3_OP_NOT:
            return f"(¬ {a[0]})"
        if k == z3.Z3_OP_IMPLIES:
            return f"({a[0]} → {a[1]})"
        if k in (z3.Z3_OP_EQ, z3.Z3_OP_IFF):
            op = "↔" if z3.is_bool(e.arg(0)) else "="
            return f"({a[0]} {op} {a[1]})"
        if k == z3.Z3_OP_DISTINCT:
            op = "↔" if z3.is_bool(e.arg(0)) else "="
            pairs = [
                f"(¬ ({a[i]} {op} {a[j]}))"
                for i in range(len(a))
                for j in range(i + 1, len(a))
            ]
            return "(" + " ∧ ".join(pairs) + ")" if pairs else "True"
        if k == z3.Z3_OP_XOR:
            return f"(¬ ({a[0]} ↔ {a[1]}))"
        if k == z3.Z3_OP_ITE:
            return f"(if {a[0]} then {a[1]} else {a[2]})"
        arithmetic = {z3.Z3_OP_ADD: "+", z3.Z3_OP_SUB: "-", z3.Z3_OP_MUL: "*"}
        if k in arithmetic:
            return join(arithmetic[k], "(0 : Int)")
        if k == z3.Z3_OP_UMINUS:
            return f"(-{a[0]})"
        cmp = {z3.Z3_OP_LE: "≤", z3.Z3_OP_LT: "<", z3.Z3_OP_GE: "≥", z3.Z3_OP_GT: ">"}
        if k in cmp:
            return f"({a[0]} {cmp[k]} {a[1]})"
        # Lean Int Euclidean operations agree with SMT for a statically
        # positive literal divisor. Variable/zero/negative divisor remains
        # outside the strict kernel fragment (including unreachable SMT terms).
        if (
            k in (z3.Z3_OP_IDIV, z3.Z3_OP_MOD)
            and z3.is_int_value(e.arg(1))
            and e.arg(1).as_long() > 0
        ):
            return f"({a[0]} {'/' if k == z3.Z3_OP_IDIV else '%'} {a[1]})"
        # Deliberately exclude other division/modulo until the full semantics
        # including SMT's underdetermined zero case are linked.
        raise PrattleError(
            f"kernel mode does not support SMT operator {e.decl().name()}"
        )


def generate_lean(obligations):
    out = [
        "/- Generated Prattle scalar proof obligations. Source-derived; do not edit. -/",
        "import Std",
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "set_option grind.warning false",
        "set_option linter.unusedVariables false",
        "set_option maxHeartbeats 1000000",
        "noncomputable section",
        "local instance (p : Prop) : Decidable p := Classical.propDecidable p",
        "",
    ]
    count = 0
    for index, ob in enumerate(obligations):
        if ob.expected != "unsat":
            continue
        try:
            query = restrict_query(ob.query)
            assertions = list(z3.parse_smt2_string(query))
            trans = Translator(assertions)
            binders = [
                f"({trans.names[k]} : {lsort(trans.constants[k])})"
                for k in sorted(trans.constants)
            ]
            binders += [f"(h{i} : {trans.tr(e)})" for i, e in enumerate(assertions)]
        except PrattleError as e:
            raise PrattleError(
                f"kernel obligation {ob.function}:{ob.line} {ob.kind}: {e}"
            ) from e
        name = f"prattle_vc_{index:05d}"
        out.append(f"-- {ob.function}, line {ob.line}: {ob.kind}")
        out.append(f"theorem {name}")
        out.extend("    " + b for b in binders)
        out.extend(
            [
                "    : False := by",
                "  classical",
                "  first | (omega; done) | (simp_all <;> omega; done) | (grind; done) | (simp_all <;> grind; done)",
                f"#print axioms {name}",
                "",
            ]
        )
        count += 1
    return "\n".join(out) + "\n", count


def check_lean(text, count, executable="lean", timeout_s=60):
    require(type(timeout_s) is int and timeout_s > 0, "kernel timeout must be positive")
    exe = shutil.which(executable)
    require(
        exe is not None, "Lean executable not found; install Lean 4.19.0 or pass --lean"
    )
    try:
        version = subprocess.run(
            [exe, "--version"], capture_output=True, text=True, timeout=10, check=True
        ).stdout.strip()
        with tempfile.TemporaryDirectory(prefix="prattle-kernel-") as tmp:
            path = Path(tmp) / "Proofs.lean"
            path.write_text(text, encoding="utf-8")
            result = subprocess.run(
                [exe, str(path)],
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
    except (subprocess.TimeoutExpired, subprocess.CalledProcessError, OSError) as e:
        raise PrattleError(f"Lean checker failed: {type(e).__name__}") from e
    output = result.stdout + "\n" + result.stderr
    require(
        result.returncode == 0,
        "Lean kernel could not check every obligation:\n"
        + output.replace(str(path), "Proofs.lean"),
    )
    # No user axioms, sorryAx, or native execution trust. Only standard core
    # principles are permitted; every emitted theorem prints its dependencies.
    seen = set()
    for m in re.finditer(
        r"'(prattle_vc_\d+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
        output,
    ):
        seen.add(m.group(1))
        axioms = {x.strip() for x in (m.group(3) or "").split(",") if x.strip()}
        require(
            axioms <= {"propext", "Classical.choice", "Quot.sound"},
            f"kernel certificate contains disallowed axiom(s): {sorted(axioms)}",
        )
    require(
        len(seen) == count,
        "Lean did not report axiom dependencies for every obligation",
    )
    return {"mode": "lean", "theorems": count, "lean_version": version}


def certify(obligations, executable="lean", timeout_s=60):
    text, count = generate_lean(obligations)
    info = check_lean(text, count, executable, timeout_s)
    return text, info
