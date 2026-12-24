# Coding-agent workflow for Prattle

- Read docs/SPEC.md before modifying syntax, solver encoding or compilation.
- Before implementing an algorithm, express its intended pre/postconditions.
  Do not weaken those contracts to make a failing build pass. Fix code or
  strengthen correct inductive invariants; flag a dubious specification.
- Use prattle verify --diagnostics-json to inspect failing VCs. A SAT model
  is a counterexample to an obligation, not always a directly executable
  input; never suppress UNKNOWN or timeout.
- Prefer --proof lean for scalar programs requiring kernel assurance. Keep
  rich sequence/example SMT mode explicit. Check actual artifact from source
  and require the intended proof mode; never trust supplied certificate text.
- For new syntax, update the grammar, symbolic semantics, compiler and
  translation validator independently, plus positive and negative tests.
- No unverified assume, admitted theorem, catch-and-ignore of proof failure,
  solver fallback from a required stronger mode, arbitrary code execution,
  mutation alias escape or new foreign calls without a documented trust rule.
- Run ruff and pytest with PRATTLE_LEAN set, check formal/*.lean, run build
  and check through the public CLI, and update docs/TEST_RESULTS.md honestly.

- For certified VM changes, read docs/ASSURANCE_BOUNDARY.md; preserve
  `compile_correct` and `run_correct`, direct contract and witness proofs,
  source regeneration, exact axiom reporting and proof-only check before run.
  Extend both the Lean source IR and VM semantics with actual induction;
  do not widen claimed scope beyond tested, kernel-checked semantics.
  Run the certified public build/check/run CLI and adversarial tests.
