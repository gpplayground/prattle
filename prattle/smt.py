"""Isolated Z3 checks of the recorded verification query."""

from __future__ import annotations

import z3


def query_solver(query: str, timeout_ms: int) -> z3.Solver:
    """Load the exact recorded query in a fresh context, then simplify.

    A fresh solver in the process-wide context alone is not enough: symbol
    allocation and AST history can affect quantified sequence search. Parsing
    the same SMT-LIB text into an independent context removes that dependency.
    Z3's equivalence-preserving simplifier eliminates vacuous quantified ranges
    and arithmetic noise before search. Neither the recorded assertions nor
    the required SAT/UNSAT verdict is changed. Unknown still fails closed.
    """
    ctx = z3.Context()
    solver = z3.Solver(ctx=ctx)
    solver.set(timeout=timeout_ms, random_seed=0)
    assertions = z3.parse_smt2_string(query, ctx=ctx)
    solver.add(*(z3.simplify(assertion) for assertion in assertions))
    return solver
