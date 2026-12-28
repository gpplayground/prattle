# Changelog

## 0.4.0rc1 — release candidate

- Added a separately selected rich certified execution profile with formal
  failure-preserving compiler simulation, checked integer sequences and
  arithmetic, pure calls, quantified contracts and typed finite range induction.
- Packaged the community contract mutation gate and fixed annotation-integrity
  checks. Added new positive, adversarial, artifact and execution tests.
- Preserves the original scalar and Python proof profiles. Not a native
  machine-code or full Python assurance claim.


## 0.3.1 — 2026-12-27

- Strengthened `at_or_zero` postconditions and added body-only mutation
  regressions (issue #1; thanks to sunholo-voight-kampff).
- Isolated and simplified Z3 queries for reliable quantified sequence proofs;
  original contracts, queries, and fail-closed proof policy are unchanged.
- Added repeated verification, replay and counterexample regression;
  no change to the certified VM assurance boundary.

## 0.3.0 — 2026-12-24

- Added certified-build, certified-check, certified-run: direct Lean IR contract
  proofs and a universally verified, executable structured stack VM compiler.
- Added actual finite fold execution, inductive single-accumulator dynamic
  range loops (unit signed strides), source-bound artifacts and checked
  satisfiability witnesses; legacy Python modes remain available.
- Added explicit assurance boundary and tests for rejection, tampering and
  runtime behavior. No machine-code refinement claim.

## 0.2.0 — 2026-12-24

- Strict Lean 4.19 kernel proof mode, generated scalar theorems, prohibited
  proof admissions, regenerated proof artifacts, anti-downgrade check.
- Structured JSON proof failure diagnostics for agent integration.
- Bounded signed and unsigned integer refinements at declared boundaries.
- Python-compatible signed integer // and %, safe normalized negative index.
- Local fresh-owned integer lists with copy, indexed assignment, append, pop
  and tuple snapshot. Reject alias assignment and mutable escape.
- Signed literal-step range-for with captured bounds and lexical induction
  index; optional invariant, structural termination, break and continue.
- Well-founded direct recursive calls via @decreases; mutual recursion
  remains unsupported.
- Machine-checked abstract loop/early-exit/range theorems.
- Regression, adversarial, dual solver and kernel tests; CI and packaging.

Compatibility: v0.1 source examples continue to verify; previously forbidden
valid negative indexing/division now work. Certificate format is v2:
regenerate old artifacts. The strict Lean mode is a scalar fragment, not an
end-to-end proof of CPython or the verifier implementation.
