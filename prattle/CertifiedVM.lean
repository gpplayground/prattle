/- Prattle's executable scalar IR, target abstract machine and verified compiler.
   This file is embedded unchanged in generated certificates. -/
import Std
set_option autoImplicit false
set_option warningAsError true
set_option grind.warning false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace PrattleVM

abbrev Env := Nat → Int

def update (env : Env) (i : Nat) (v : Int) : Env :=
  fun j => if j = i then v else env j

def fromArgs (args : List Int) : Env := fun i => args[i]?.getD 0

inductive Op where
  | add | sub | mul | eq | lt | le
  deriving Repr

def applyOp : Op → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .eq, a, b => if a = b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0
  | .le, a, b => if a ≤ b then 1 else 0

-- Exact, structurally terminating finite folds. The counter is a natural.
def foldNat (f : Nat → Int → Int) (initial : Int) : Nat → Int
  | 0 => initial
  | n + 1 => f n (foldNat f initial n)

def foldOption (f : Nat → Int → Option Int) (initial : Int) : Nat → Option Int
  | 0 => some initial
  | n + 1 => (foldOption f initial n).bind (f n)

theorem foldOption_correct (f : Nat → Int → Int) (g : Nat → Int → Option Int)
    (h : ∀ n a, g n a = some (f n a)) (initial : Int) (n : Nat) :
    foldOption g initial n = some (foldNat f initial n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [foldOption, foldNat, ih, h]

theorem fold_invariant (f : Nat → Int → Int) (initial : Int) (bound : Nat)
    (inv : Nat → Int → Prop) (init : inv 0 initial)
    (step : ∀ i a, i < bound → inv i a → inv (i+1) (f i a)) :
    inv bound (foldNat f initial bound) := by
  have aux : ∀ i, i ≤ bound → inv i (foldNat f initial i) := by
    intro i
    induction i with
    | zero => intro _; exact init
    | succ i ih =>
      intro hi
      exact step i _ (by omega) (ih (by omega))
  exact aux bound (Nat.le_refl bound)

-- Source IR. Boolean values are canonical integers 0 and 1.
inductive Expr where
  | lit (value : Int)
  | var (index : Nat)
  | bin (op : Op) (left right : Expr)
  | ite (condition yes no : Expr)
  | fold (count initial : Expr) (index accumulator : Nat) (body : Expr)
  deriving Repr

def eval (env : Env) : Expr → Int
  | .lit v => v
  | .var i => env i
  | .bin op a b => applyOp op (eval env a) (eval env b)
  | .ite c a b => if eval env c ≠ 0 then eval env a else eval env b
  | .fold count initial idx acc body =>
    foldNat (fun i a => eval (update (update env idx (Int.ofNat i)) acc a) body)
      (eval env initial) (eval env count).toNat

-- Target code is a finite tree of stack instructions; branch consumes
-- the condition and selects exactly one continuation. Stack faults are explicit.
inductive Code where
  | halt
  | push (value : Int) (next : Code)
  | load (index : Nat) (next : Code)
  | bin (op : Op) (next : Code)
  | branch (yes no : Code)
  | loop (index accumulator : Nat) (body next : Code)
  deriving Repr

def execute (env : Env) : Code → List Int → Option (List Int)
  | .halt, stack => some stack
  | .push v k, stack => execute env k (v :: stack)
  | .load i k, stack => execute env k (env i :: stack)
  | .bin op k, b :: a :: stack => execute env k (applyOp op a b :: stack)
  | .bin _ _, _ => none
  | .branch yes no, c :: stack =>
    if c ≠ 0 then execute env yes stack else execute env no stack
  | .branch _ _, [] => none
  | .loop idx acc body k, count :: initial :: stack =>
    let result := foldOption (fun i a =>
      match execute (update (update env idx (Int.ofNat i)) acc a) body [] with
      | some [v] => some v
      | _ => none) initial count.toNat
    result.bind (fun value => execute env k (value :: stack))
  | .loop _ _ _ _, _ => none

-- Continuation-passing compiler. Defined in Lean, rather than generated Python.
def compile : Expr → Code → Code
  | .lit v, k => .push v k
  | .var i, k => .load i k
  | .bin op a b, k => compile a (compile b (.bin op k))
  | .ite c a b, k => compile c (.branch (compile a k) (compile b k))
  | .fold count initial idx acc body, k =>
    compile initial (compile count (.loop idx acc (compile body .halt) k))

-- Full, universally quantified continuation simulation, not tests of examples.
theorem compile_correct (env : Env) (e : Expr) (k : Code) (stack : List Int) :
    execute env (compile e k) stack = execute env k (eval env e :: stack) := by
  induction e generalizing env k stack with
  | lit v => rfl
  | var i => rfl
  | bin op a b iha ihb =>
    simp only [compile, iha, ihb, execute, eval]
  | ite c a b ihc iha ihb =>
    simp only [compile, ihc, execute, eval]
    split <;> simp_all
  | fold count initial idx acc body ihc ihi ihb =>
    simp only [compile, ihi, ihc, execute, eval]
    have h : ∀ i a,
        (match execute (update (update env idx (Int.ofNat i)) acc a)
          (compile body .halt) [] with
         | some [v] => some v
         | _ => none) =
        some (eval (update (update env idx (Int.ofNat i)) acc a) body) := by
      intro i a
      simp [ihb, execute]
    rw [foldOption_correct _ _ h]
    rfl

def run (env : Env) (e : Expr) : Option Int :=
  match execute env (compile e .halt) [] with
  | some [v] => some v
  | _ => none

-- Every compiled expression terminates at the modeled VM and returns exactly
-- one value, never a stack underflow, irrespective of external input.
theorem run_correct (env : Env) (e : Expr) : run env e = some (eval env e) := by
  simp [run, compile_correct, execute]

#print axioms foldOption_correct
#print axioms fold_invariant
#print axioms compile_correct
#print axioms run_correct

end PrattleVM
