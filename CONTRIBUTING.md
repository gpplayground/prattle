# Development

1. Install dependencies with `python -m pip install -r requirements-tested.txt`
   and `python -m pip install -e . ruff==0.17.8 build==1.6.1`.
2. Add positive and negative tests for grammar, verification and translation.
   A language feature is incomplete until its proof obligations AND native
   Python behavior agree. Include tests for mutation, aliasing, early exits,
   zero/negative edge cases and type errors where applicable.
3. Run `ruff format prattle tests scripts`, `ruff check prattle tests scripts`,
   and `python -m pytest -q`. Install Lean 4.19.0 and set PRATTLE_LEAN so strict
   tests run, not skip.
4. Run `lean formal/ReferenceErasure.lean`, `lean formal/LoopRule.lean` and
   `lean formal/LoopControl.lean`. Run strict build/check and `python -m build`.
5. Document changed semantics, trusted components and unsupported features;
   do not claim equivalent assurance to Rattle without an end-to-end theorem.

Never add an unchecked assume, skip unknown proof obligations, admit a Lean
theorem, or weaken a test merely to accept a desired program. Keep verifier
and translation-validator transformations independently implemented.

For certified VM work, check `lean prattle/CertifiedVM.lean`, and use
the `certified-build`, `certified-check` and `certified-run` commands in
README. Proofs must cover the executed compiler and VM, not a parallel
reference implementation. Review docs/ASSURANCE_BOUNDARY.md and use a
negative test to show any newly required theorem cannot be bypassed.
