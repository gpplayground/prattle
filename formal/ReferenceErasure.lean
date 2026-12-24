/-
Prattle reference model, v0.1.0.
Machine-checked theorem for erasure of proof annotations in a small imperative
integer fragment. This is a separate specification of the lowering idea; it
does not establish correctness of the Python AST front end, SMT generator,
CPython compiler, runtime, or the full Prattle implementation.
No external libraries or user-added axioms/admissions are used. Lean core principles are reported by #print axioms.
-/
set_option warningAsError true

namespace PrattleReference

abbrev Env := Nat → Int

def update (s : Env) (x : Nat) (v : Int) : Env :=
  fun y => if y = x then v else s y

inductive IExpr where
  | lit : Int → IExpr
  | var : Nat → IExpr
  | add : IExpr → IExpr → IExpr
  | sub : IExpr → IExpr → IExpr
  | mul : IExpr → IExpr → IExpr

def ieval (s : Env) : IExpr → Int
  | .lit n => n
  | .var x => s x
  | .add a b => ieval s a + ieval s b
  | .sub a b => ieval s a - ieval s b
  | .mul a b => ieval s a * ieval s b

inductive BExpr where
  | lit : Bool → BExpr
  | le : IExpr → IExpr → BExpr
  | eq : IExpr → IExpr → BExpr
  | neg : BExpr → BExpr
  | conj : BExpr → BExpr → BExpr
  | disj : BExpr → BExpr → BExpr

def beval (s : Env) : BExpr → Bool
  | .lit b => b
  | .le a b => decide (ieval s a ≤ ieval s b)
  | .eq a b => decide (ieval s a = ieval s b)
  | .neg a => !(beval s a)
  | .conj a b => beval s a && beval s b
  | .disj a b => beval s a || beval s b

inductive Source where
  | skip
  | prove : BExpr → Source
  | assign : Nat → IExpr → Source
  | ret : IExpr → Source
  | seq : Source → Source → Source
  | branch : BExpr → Source → Source → Source
  | loop : BExpr → List BExpr → IExpr → Source → Source

inductive Core where
  | skip
  | assign : Nat → IExpr → Core
  | ret : IExpr → Core
  | seq : Core → Core → Core
  | branch : BExpr → Core → Core → Core
  | loop : BExpr → Core → Core

inductive Outcome where
  | normal : Env → Outcome
  | returned : Int → Outcome

def erase : Source → Core
  | .skip => .skip
  | .prove _ => .skip
  | .assign v e => .assign v e
  | .ret e => .ret e
  | .seq a b => .seq (erase a) (erase b)
  | .branch g a b => .branch g (erase a) (erase b)
  | .loop g _ _ b => .loop g (erase b)

-- Logical annotations are ghost-only. An exhausted evaluator returns none;
-- this fuel model is a reference semantics, not a machine resource model.
def runSource : Nat → Source → Env → Option Outcome
  | 0, _, _ => none
  | _+1, .skip, s => some (.normal s)
  | _+1, .prove _, s => some (.normal s)
  | _+1, .assign x e, s => some (.normal (update s x (ieval s e)))
  | _+1, .ret e, s => some (.returned (ieval s e))
  | n+1, .seq a b, s =>
      match runSource n a s with
      | none => none
      | some (.returned v) => some (.returned v)
      | some (.normal s') => runSource n b s'
  | n+1, .branch g a b, s =>
      if beval s g then runSource n a s else runSource n b s
  | n+1, .loop g inv dec b, s =>
      if beval s g then
        match runSource n b s with
        | none => none
        | some (.returned v) => some (.returned v)
        | some (.normal s') => runSource n (.loop g inv dec b) s'
      else some (.normal s)

def runCore : Nat → Core → Env → Option Outcome
  | 0, _, _ => none
  | _+1, .skip, s => some (.normal s)
  | _+1, .assign x e, s => some (.normal (update s x (ieval s e)))
  | _+1, .ret e, s => some (.returned (ieval s e))
  | n+1, .seq a b, s =>
      match runCore n a s with
      | none => none
      | some (.returned v) => some (.returned v)
      | some (.normal s') => runCore n b s'
  | n+1, .branch g a b, s =>
      if beval s g then runCore n a s else runCore n b s
  | n+1, .loop g b, s =>
      if beval s g then
        match runCore n b s with
        | none => none
        | some (.returned v) => some (.returned v)
        | some (.normal s') => runCore n (.loop g b) s'
      else some (.normal s)

/-- For every fuel bound, starting state and annotated reference program,
the compiled core has exactly the same outcome as the source. -/
theorem erasure_preserves (fuel : Nat) (p : Source) (s : Env) :
    runCore fuel (erase p) s = runSource fuel p s := by
  induction fuel generalizing p s with
  | zero => rfl
  | succ fuel ih =>
    cases p with
    | skip => rfl
    | prove h => rfl
    | assign x e => rfl
    | ret e => rfl
    | seq a b =>
      simp only [erase, runCore, runSource, ih]
    | branch g a b =>
      simp only [erase, runCore, runSource, ih]
    | loop g inv dec b =>
      simp only [erase, runCore, runSource]
      rw [ih b s]
      split
      · split
        · rfl
        · rfl
        · exact ih (.loop g inv dec b) _
      · rfl

/-- A finite, successful reference execution is preserved in the core. -/
theorem successful_run_preserved (fuel : Nat) (p : Source) (s : Env) (o : Outcome)
    (h : runSource fuel p s = some o) :
    runCore fuel (erase p) s = some o := by
  rw [erasure_preserves, h]

#print axioms erasure_preserves
#print axioms successful_run_preserved

-- Executable sanity check: a loop with ghost annotations increments x to 4.
def exampleProgram : Source :=
  .seq (.assign 0 (.lit 0))
    (.seq (.loop (.le (.var 0) (.lit 3)) [.le (.lit 0) (.var 0)]
      (.sub (.lit 4) (.var 0))
      (.seq (.prove (.le (.lit 0) (.var 0))) (.assign 0 (.add (.var 0) (.lit 1)))))
      (.ret (.var 0)))

def returnedValue : Option Outcome → Option Int
  | some (.returned v) => some v
  | _ => none

#eval returnedValue (runSource 30 exampleProgram (fun _ => 0))
#eval returnedValue (runCore 30 (erase exampleProgram) (fun _ => 0))
end PrattleReference
