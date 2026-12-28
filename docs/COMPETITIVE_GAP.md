# Competitive gap analysis — Rattle, Nagini and Prattle

**Recommendation:** Advance Prattle as a proof-gated Python application
language and AI-agent workflow. Rattle's verified compiler is a much deeper
assurance project. Nagini already verifies typed Python with more expressive
heap and concurrency reasoning. Prattle should compete on proof ergonomics,
checked artifacts and straightforward incremental adoption, not claim a
novelty or parity it has not yet demonstrated.

The original v0.1 assessment identified weak proof trust, restricted
runtime semantics and inconvenient while-only loops. v0.2 fixes concrete
parts of those gaps.

| Area | v0.1 | v0.2 implemented | What still separates it from Rattle |
|---|---|---|---|
| Proof trust | SMT UNSAT + replay, reference Lean theorem | Strict scalar Lean-kernel checking of the actual generated VCs; proof artifact regeneration and anti-downgrade | Verified source/IR/VC translation, kernel proof support for sequences, recursive structures, heap/FFI; machine artifact refinement theorem |
| Runtime safety | int/bool/immutable tuple; restricted division/index | Refined i/u8/16/32/64, signed // and %, safe negative indexing, owned mutable integer lists, no aliases, checked entry guards | General ownership/permissions, records, arrays/objects, exceptions, concurrency, resource/effect models and verified runtime/foreign interfaces |
| Loops | while with explicit invariant & variant | native range-for including signed literal strides, optional invariant, break/continue backedge proofs, exact captured bounds, direct well-founded recursion | Automated invariant synthesis, nested mutable data/loops, lexicographic measures, mutual recursion, richer iterator/effect and progress proofs |
| Developer tooling | CLI + ZIP prototype | structured diagnostics, CI, package build and tests on two Python versions | IDE integration, specification suggestions, performance, incremental dependency graph, proof cache and real projects |

Suggested rubric, based on implemented evidence rather than a performance
benchmark (0–5; 5 is broad advanced prototype capability):

| Dimension | Prattle 0.1 | Prattle 0.2 | Rattle research preview |
|---|---:|---:|---:|
| Functional proof assurance | 3 | 4 for scalar strict / 3 for sequences | 5 |
| Runtime safety coverage | 2 | 3 | 5 |
| Loops and termination | 3 | 4 | 4 |
| Verified compiler depth | 2 | 2 | 4 |
| General expressiveness | 1 | 2 | 4 |

Scores are qualitative; no claim that the projects are equal in assurance,
performance or maturity. Rattle proves MIR-to-modeled-x86/Linux semantics
but has a trusted surface frontend, bootstrap and environment assumptions,
and its own threat model documents known holes. Prattle trusts CPython and
its own compiler/VC encoder. Nagini's Viper-based typed Python research
already addresses permissions and concurrency. Sources:
[Anthropic Rattle](https://github.com/anthropics/rattle),
[Rattle threat model](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md),
[Nagini CAV 2018](https://pm.inf.ethz.ch/publications/EilersMueller18.pdf).

## v0.3: now an actual executable model compiler

v0.3 adds the source-bound certified VM profile. Its compiler and machine
semantics are defined in Lean, with a universally quantified simulation proof
for arbitrary IR expressions, continuations and stacks. It executes that
same compiled code, including actual finite folds. Each exported function
has direct contract and execution theorems, as well as a satisfiability
witness checked in Lean. No legacy VC encoder is involved in this profile.
Its scope is intentionally smaller than the rich Python profile.

Using the same eight-criterion rubric originally shown to the user:

| Criterion (1–5, judgment) | Rattle | Prattle v0.1 | Prattle v0.2 | Prattle v0.3 |
|---|---:|---:|---:|---:|
| Functional correctness proofs | 5 | 3 | 4 | 4 |
| Memory and runtime safety | 5 | 2 | 3 | 3 |
| Loop/termination verification | 4 | 3 | 4 | 4 |
| Verified compilation | 4 | 2 | 2 | 3 |
| Language expressiveness | 4 | 1 | 2 | 2 |
| Ease for Python developers | 1 | 4 | 4 | 4 |
| Potential developer reach | 3 | 5 | 5 | 5 |
| Demonstrated maturity | 3 | 1 | 2 | 2 |
| Total | 29 | 21 | 26 | 27 |

The v0.3 verified compilation improvement reflects the real IR-to-VM theorem,
not native machine-code parity. The 4/5 proof score applies to the supported
strong scalar profiles; rich collections still use the weaker SMT profile.
The broad language scores reflect the retained features, not simultaneous
support for everything in certified VM mode. These are qualitative scores,
not normalized probabilities or test benchmarks. For exact boundaries see
[ASSURANCE_BOUNDARY.md](ASSURANCE_BOUNDARY.md).

## Roadmap, ordered by competitive impact

1. **Proof foundation (highest priority).** Extend the checked Lean scalar IR
   to all typed language semantics; prove VC generation and its SMT/Lean encoding sound.
   Add independently checked proofs for sequences, arrays, quantifiers,
   nonlinear integer arithmetic and verified libraries. Evaluate Alethe/
   Carcara and proof-term reconstruction without permitting trust steps.
   Acceptance: malformed/forged proofs fail independent checker; formal
   theorem covers the actual compiler's generated obligations, not toy IR.
2. **Runtime boundary.** Extend the verified small stack machine to native execution,
   mechanize the lowering/refinement and loader, add explicit
   ownership/borrowing and frame conditions for mutable aggregates,
   effects/exception contracts, and verified foreign boundaries. Acceptance:
   end-to-end proof binds actual generated artifact; no unmarked assumed
   calls or alias violations.
3. **Loops and recursion.** Add automatic invariant templates/AI suggestions
   with mandatory checker acceptance, lexicographic / multiset measures,
   mutable ownership reasoning over iterators, mutual recursion, and
   library algorithms with quantified data invariants. Acceptance: verified
   sorting/search, parser and queue/data transformation suites with
   negative mutants; no finite-unrolling claims.
4. **Agent/product.** Contracts-first edits; proof-state structured API,
   independent proof CI gate and untrusted generated changes; real Python
   integration tests. Compare automation time, successful proofs, annotation
   burden, false accepts/rejects, and native runtime across identical
   tasks against Nagini and ordinary typed Python. Do not count unsupported
   tasks as successful. Measure before claiming faster or more complete.

A revolutionary product would combine checked proof-carrying builds with
a smooth Python and coding-agent workflow; a complete verified backend
is a separate substantial research effort.


## 0.4 release candidate

The rich VM adds a separate proved abstract target supporting dynamic integer
collections, checked integer arithmetic, quantified finite contracts and
one-accumulator range induction. Its actual compiler theorem preserves
successful and failed computations; a function theorem establishes successful
typed execution under the precondition. This narrows the proof/runtime
coverage gap without changing the trusted source-lowering or modeled-ISA
boundary. The existing Python backend is not silently substituted.

A conservative qualitative technical rubric would move runtime safety from
3 to 4 on this newly checked subset (not unrestricted heap safety), and
expressiveness from 2 toward 3. The native compiler score remains 3:
there is still no proved x86/Linux executable. The Rattle comparison is not
a measured benchmark. General while/recursion, nested ownership and machine
code remain open; see [RICH_ASSURANCE.md](RICH_ASSURANCE.md).
