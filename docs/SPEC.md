# Prattle language and verification specification — v0.3.0

**Status:** implemented research subset, unaudited. The source of truth is
the grammar/type checker and proof engine, constrained by this specification.
Disagreement is a bug, not permission to assume a result.

## 1. Design and assurance

A Prattle source file (.pr, UTF-8 Python syntax) contains typed functions,
contracts and proof annotations. A successful verified build requires
type/grammar checks, satisfiability of mathematical input requirements, and
checked safety, functional and termination claims in its selected profile.
The Python profiles discharge VCs and validate executable AST/bytecode;
the certified VM profile checks direct executable-model theorems. No explicit
unchecked assume or unverified build is provided. Unknown or timeout fails.

Three assurance profiles are supported:

- **Certified VM (v0.3):** a restricted scalar frontend lowers to the
  Lean IR in prattle/CertifiedVM.lean. A universal checked compiler
  simulation theorem connects the executable abstract machine to its IR.
  Each function's contract and precondition witness are checked directly
  in Lean; `certified-run` rechecks and executes that actual VM.
  This mode's closed subset and assumptions are specified separately in
  [ASSURANCE_BOUNDARY.md](ASSURANCE_BOUNDARY.md). The remaining sections
  describe the unchanged v0.2 Python profiles.

- **SMT:** Z3 must establish UNSAT for every negated verification obligation.
  Optional cvc5 must independently agree on every listed query (including
  SAT consistency); no solver result is treated as a test sample.
- **Lean strict:** The same source-derived UNSAT queries additionally become
  universally quantified Lean theorems over their assertions, concluding
  False. All must type-check in Lean 4.19.0. Only the core foundations
  propext, Quot.sound and Classical.choice are accepted; no sorryAx,
  custom axioms, native-decide trust, unsupported proof rules or unverified
  fallback. Z3 still checks mathematical consistency (SAT) and generates
  its verdict before the Lean pass. See section 8.

The two Python profiles are not end-to-end machine verification equivalent
to Rattle. Their complete VC generator, typed syntax/encoding, SMT-to-Lean translation,
translation validation, Python compiler/runtime and environment remain
in the trusted base. For the certified VM, unlike those profiles, the
IR-to-VM compiler is mechanized; execution of Lean on the actual host
remains trusted. The independent reference Lean modules of v0.2 prove
explicitly modeled rules, not those implementation components.

## 2. Types, ownership and declarations

| Type | Semantics | Runtime representation |
|---|---|---|
| int | Arbitrary mathematical signed integer | exact Python int |
| bool | Boolean, not a subtype of int | exact Python bool |
| i8/i16/i32/i64 | signed int refined to [-2^(w-1), 2^(w-1)-1] | int |
| u8/u16/u32/u64 | int refined to [0, 2^w-1] | int |
| tuple[int, ...] | finite immutable integer sequence | exact tuple of exact ints |
| list[int] | exclusively owned local mutable integer sequence | fresh exact list |

Parameters and return values require annotations. Required positional
parameters are immutable. Mutable list parameters and returns are forbidden;
pass tuples or return tuple(buffer) to snapshot. Local declarations must be
initialized at function-body level, not nested blocks. Assignment preserves
the declared type. A refined integer may be used as int; integer arithmetic
produces mathematical int. Every conversion into a bounded type (local
declaration/assignment, return, function argument) proves the interval;
parameters are checked on entry, abstract bounded values retain range
constraints. No arithmetic wrapping is implied. Python arbitrary precision
means intermediate operations are not fixed-width instructions.

Lists may be created/assigned only by a fresh list literal or list(sequence)
copy; list-to-list alias assignment and list += are rejected. Element types
are exact ints. Owned lists cannot be placed in tuples, passed to user
functions, returned, shared through globals or captured. Read len, indexing,
comparison, list/tuple copy and concatenation are allowed. Mutation is
limited to indexed assignment, append(value) and pop() as a statement
discarding the removed element. Every mutation is modeled as a new symbolic
sequence value for that sole owner. An out-of-bounds access or empty pop
must be proved impossible. No slices, nested mutable objects, references,
classes, dictionaries or foreign calls are supported.

Only names starting with an ASCII letter, followed by ASCII letters, digits
or underscores, are supported after Python AST normalization. Builtins,
contract keywords, refined type names and result are reserved. Locals and
loop binders may not shadow function names. No module-level executable code,
imports, globals, exceptions, attributes (except allowed mutation statements),
closures, dynamic dispatch, reflection or external effects.

## 3. Surface grammar (informative)

    module    ::= function+
    function  ::= requires* ensures* [decreases] def name(params) -> type: block
    requires  ::= @requires(proof_expr)
    ensures   ::= @ensures(proof_expr)
    decreases ::= @decreases(int_proof_expr)
    statement ::= name: type = expr | name = expr | name op= expr
                | name[index] = expr | name.append(expr) | name.pop()
                | if expr: block [else: block]
                | while expr: invariant+ decreases_stmt block
                | for fresh_name in range(args): invariant* block
                | return expr | assert proof_expr | prove(proof_expr)
                | break | continue | pass
    invariant ::= invariant(bool_proof_expr)
    decreases_stmt ::= decreases(int_proof_expr)
    range_args ::= stop | start, stop | start, stop, nonzero_integer_literal

AST grammar checking is normative (see frontend.py). Indentation and
operator precedence follow Python. Return expressions are mandatory.
Conditions must have type bool; implicit truthiness is disallowed.
The for binder is lexical: fresh, immutable in body, unavailable after loop.
The compiler emits a native Python for, but its residual loop variable is
not accessible to verified code. No loop-else, for over arbitrary iterables,
keyword arguments, default arguments, pattern matching or implicit return.

## 4. Expression semantics and safety

Constants are ints and bools. Arithmetic + - * and unary +/- are exact
unbounded integers. // and % follow Python for **both divisor signs**;
nonzero divisor is mandatory. For symbolic x,y:

    q = if y > 0 then SMT-div(x,y) else SMT-div(-x,-y)
    mod = x - y*q

Positive-denominator SMT integer division matches floor arithmetic. The
selected branch denominator is positive when y != 0. No /, float, bitwise
operators or exponentiation in v0.2.

Ordering is integer-only. Equality requires same logical type (numeric
refinements may mix; bool is not int; list and tuple are distinct).
and/or/not require bool, and short-circuit. Chained comparisons preserve
one evaluation of each operand; ternary branches must agree in type
(numeric types unify to int). For guarded expressions, side conditions
and any callee facts are attached only under the execution guard.
Calls are pure at their external interface, with local list mutations
not escaping.

len, abs, two-argument min/max, list(sequence), tuple(sequence) and sequence
literals use ordinary Python meanings. Tuple/list + concatenates equal
sequence types. For a sequence length L, an index i must satisfy
-L <= i < L. The SMT nth index is if i<0 then i+L else i. This supports
Python negative indexing, including -L, and rejects all out-of-range
accesses. Indexed list assignment updates prefix + singleton + suffix.
append concatenates one singleton; pop is a statement removing the final
element and requires length > 0. These are exact mathematical finite
sequence models. Resource exhaustion and CPython bugs are excluded.

## 5. Contracts, proof hints and call rules

Ordered @requires(P) clauses constrain typed entry parameters. The verifier
checks their definedness with earlier facts and their joint mathematical
satisfiability, including refinement bounds. Contradictory input requirements
are rejected (mathematical satisfiability is not a claim of realizability
under finite machine resources). @ensures(Q) clauses see original immutable
parameters plus result; old(parameter) refers to the entry value. Other
locals cannot appear. All return paths prove result type/range, definedness
and every ordered postcondition. A function with no ensures makes no
functional claim beyond type, supported safety and termination.

prove(P) and assert P create mandatory proof obligations. Only proven facts
may become new assumptions. Proof-only expressions can use bounded
forall(i,lo,hi,predicate) / exists(i,lo,hi,predicate); the binder scopes only
the predicate, range lo <= i < hi. They require predicate definedness for
every member. Empty universal is true, empty existential false. No
unproved axiom declarations. Proof formulas cannot call user functions.
Requires quantifiers are translated to Python all/any over range at the
external boundary; all other ghost annotations are erased.

Modular call: prove every parameter's type/range and every callee requires.
Use a fresh well-typed/range-constrained symbolic result and add the callee's
independently verified ensures. Acyclic calls are verified in dependency order.

Direct self-recursion is admitted only with @decreases(M), an integer
measure over entry parameters after requires/ensures decorators. Prove
M>=0 at function entry. For each self-call, prove callee requires and
0<=M(new_args)<M(entry_args) before assuming its ensures by well-founded
induction. Mutual recursion is forbidden. Total correctness excludes
finite stack exhaustion in the actual CPython runtime and interruptions.

## 6. Verification conditions and control transfer

A symbolic state (env, facts, old, flow) maps locals to typed SMT expressions.
The front end traverses all accepted syntax, including dead branches.
A VC with path facts A and assertion G is encoded as A and not G; only
UNSAT discharges it. The separate precondition consistency query requires SAT.
An SMT counterexample may describe an abstract loop/call state, not a concrete
input that necessarily executes the offending path.

SMT query generation preserves the complete source-derived assertion text and
its digest. Z3 verifies and replays that exact text in a fresh context per
obligation, applying Z3's equivalence-preserving simplifier before search to
reduce arithmetic and quantified-sequence noise. No assumption, contract,
loop invariant or theory is dropped or weakened. The original query remains
available for independent cvc5 replay and Lean translation. The required
SAT/UNSAT result and fail-closed handling of UNKNOWN or timeout are unchanged.
Context isolation reduces dependence on earlier queries; it does not make
SMT complete or guarantee that every valid obligation finishes in time.

Assignment verifies RHS, refines the new value, and changes the symbolic
binding. If branches fork facts; short-circuit guards conditional facts.
Every return proves its postconditions. An implicit fallthrough requires
proof of false. Normal state paths proceed; break/continue paths are carried
only to their innermost loop.

### While

All while loops begin with one or more invariants and one decreases measure.
Prove initiation in the concrete incoming state. Havoc every syntactically
modified local, including a mutated owned list, to a fresh typed value;
unchanged bindings and entry facts persist. At the inductive head assume
well-defined invariants; under the condition prove measure nonnegative.
Verify the body. Every normal or continue backedge proves invariant
preservation and strict measure decrease. A break exits using its actual
abstract state and does NOT assume an invariant not proved at that break.
A return proves function postconditions. The ordinary loop exit uses
invariants and negated condition. This is induction, not unrolling.

### Finite range-for

Evaluate start/stop once in the incoming state; default start=0 and stride=1.
The stride must be a nonzero signed constant literal. Let w=abs(stride),
d=stop-start for positive stride or start-stop for negative stride, and

    N = if d > 0 then floor((d+w-1)/w) else 0
    i(k) = start + stride*k, for 0 <= k <= N.

The verifier introduces k, a ghost count; the cursor at initiation is start.
The active condition is k<N. Prove optional invariants at k=0, then havoc
modified locals and assume them at an arbitrary structural range head.
Advance k by one on every normal or continue edge and prove preservation.
Structural termination follows from N-k, so no user decreases clause is
needed. Normal exit has k=N (the ghost cursor may overshoot stop); the
break exit uses the actual state at break. The binder is removed after
each exit; the Python variable after loop is not usable by verified code.
An empty range still has a ghost initiation at k=0. Invariants should
describe the next cursor, not only values encountered on active iterations.
Without explicit invariants the verifier knows type and structural range
facts, but may be unable to prove state-dependent postconditions.

### Reference machine-checked models

formal/ReferenceErasure.lean proves ghost-annotation erasure for a modeled
integer/Boolean imperative core. formal/LoopRule.lean proves finite
termination with an invariant and decreasing natural measure.
formal/LoopControl.lean extends the reference rule to break/continue and
proves finite range-counter induction and strict structural decrease.
The theorems are actual Lean kernel-checked statements; they are reference
models, not a formal proof of the Python implementation or exact range
translation.

## 7. Build, gateway and artifacts

The compiler copies executable syntax, erases ghost clauses and statements,
inserts entry type and range checks and ordered requires guards, converts
bounded annotations to int and inserts pass in emptied blocks. Runtime
TypeError/ValueError at an invalid external entry is deliberate; callers
meeting contracts should not trigger those checks. CPython handles native
operators and mutable local lists. No unchecked native foreign code is
introduced. The independently written translation validator reparses target
Python, validates every type/range/contract guard and normalized annotation,
and compares the executable statement/control-flow AST to the source.
It uses byte-for-byte regeneration for optional CPython checked-hash bytecode
without unmarshalling supplied executable artifacts. CPython stays trusted.

A build publishes a new directory only after verification and validation:
module.py, optional module.pyc, certificate.json, and proofs.lean in strict
mode. Certificate format prattle-vc-2 binds source SHA256, output SHA256,
proof mode, verified query list, per-query digest, function, line,
kind, expected and actual status, solver version, explicit assumptions
and optional kernel theorem count. No digital signature or security
attestation is claimed. Regenerate v0.1 artifacts.

The checker re-verifies source and compares the freshly derived obligation
list, compares artifacts against their stored digests and independently
validates translation. In Lean mode it regenerates theorems, checks them
with Lean, and checks that saved proof source equals freshly generated
source. Explicit check --proof lean prevents a weaker/downgraded record
being accepted in that assurance profile. Replay alone only checks listed
SMT queries and is not source binding. Do not execute supplied artifacts
solely because they carry a certificate.

## 8. Strict Lean scalar certificate semantics

For each UNSAT query with free scalar constants x and assertions A1..An,
Prattle's translator emits:

    theorem prattle_vc_N (x1 : Int) ... (h1 : A1) ... (hn : An) : False := by
      classical
      first | omega | ... | grind

The theorem validates a contradiction for every assignment. Boolean
constants/formulas map to Lean Prop, Boolean equality to iff; integers
map to Int, with arithmetic, order, comparisons and conditional terms.
Scalar first-order quantifiers are supported when the kernel tactics can
prove them. Positive literal division/modulo operands can be translated
when directly represented in SMT; variable-divisor/zero semantics and
sequence sorts are deliberately not admitted in strict mode. Tactics may
fail even for true queries. All accepted proofs must be checked by the Lean
kernel; warnings-as-errors are enabled, and every theorem's dependencies
must be reported and restricted to allowed Lean core foundations. Z3
cannot bypass this gate by claiming UNSAT. Tests deliberately feed a
false UNSAT verdict and require Lean rejection.

The **trusted component** is still the encoding of the source obligations
and the SMT-to-Lean translator. No formal theorem links all its inputs to
Lean propositions, and the actual bytecode/runtime are not mechanized.
Strict proof coverage is all-or-nothing for a chosen build; unsupported
theory is an error. Default SMT mode is a separate, explicitly weaker
profile for richer sequence programs. This is not the same as a verified
compiler theorem for machine code.

## 9. CLI, references and limitations

See README, COMPETITIVE_GAP and TEST_RESULTS for workflow, comparative
evaluation and evidence. Z3 theory and Python operator models are based on
the published SMT and Python semantics. All user-facing proof limits and
assurance tiers should be explicit.

Primary references:

- Rattle: https://github.com/anthropics/rattle
- Rattle threat model: https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md
- Nagini, Eilers/Mueller, CAV 2018: https://pm.inf.ethz.ch/publications/EilersMueller18.pdf
- Z3 arithmetic: https://microsoft.github.io/z3guide/docs/theories/Arithmetic/
- Z3 sequences: https://microsoft.github.io/z3guide/docs/theories/Sequences/
- Lean: https://lean-lang.org/doc/reference/latest/
- CPython expressions: https://docs.python.org/3.12/reference/expressions.html
