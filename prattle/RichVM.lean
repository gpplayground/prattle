/- Executable rich IR and stack machine. Runtime failures are explicit Option.none.
   The compiler theorem covers failure as well as successful evaluation. -/
import Std
import Lean
set_option autoImplicit false
set_option warningAsError true
set_option grind.warning false
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
namespace PrattleRich

inductive Value where
  | int (n : Int)
  | seq (xs : List Int)
  deriving Repr, DecidableEq

abbrev Env := Nat → Value
def update (env : Env) (i : Nat) (v : Value) : Env :=
  fun j => if j = i then v else env j
def fromArgs (args : List Value) : Env := fun i => args[i]?.getD (.int 0)
def truth (b : Bool) : Value := .int (if b then 1 else 0)

inductive Un where
  | length | neg | pop
  deriving Repr
inductive Bin where
  | add | sub | mul | div | mod | eq | lt | le | get | append
  deriving Repr

-- Python floor division, including negative divisors. Zero is a fault.
def pyDiv (a b : Int) : Int := if b > 0 then a / b else (-a) / (-b)
def pyMod (a b : Int) : Int := a - b * pyDiv a b
def index (xs : List Int) (i : Int) : Option Int :=
  let j := if i < 0 then i + Int.ofNat xs.length else i
  if j < 0 then none else xs[j.toNat]?

@[simp] theorem index_nat (xs : List Int) (j : Nat) :
    index xs (Int.ofNat j) = xs[j]? := by
  have h : ¬ (j : Int) < 0 := Int.not_lt.mpr (Int.ofNat_nonneg j)
  simp [index, Int.ofNat_eq_coe, h]


def unary : Un → Value → Option Value
  | .length, .seq xs => some (.int (Int.ofNat xs.length))
  | .neg, .int n => some (.int (-n))
  | .pop, .seq xs => if xs.isEmpty then none else some (.seq xs.dropLast)
  | _, _ => none

def binary : Bin → Value → Value → Option Value
  | .add, .int a, .int b => some (.int (a+b))
  | .sub, .int a, .int b => some (.int (a-b))
  | .mul, .int a, .int b => some (.int (a*b))
  | .div, .int a, .int b => if b = 0 then none else some (.int (pyDiv a b))
  | .mod, .int a, .int b => if b = 0 then none else some (.int (pyMod a b))
  | .eq, a, b => some (truth (decide (a = b)))
  | .lt, .int a, .int b => some (truth (decide (a < b)))
  | .le, .int a, .int b => some (truth (decide (a ≤ b)))
  | .get, .seq xs, .int i => (index xs i).map Value.int
  | .append, .seq xs, .int v => some (.seq (xs ++ [v]))
  | _, _, _ => none

def branch (v : Value) (yes no : Unit → Option Value) : Option Value :=
  match v with
  | .int n => if n ≠ 0 then yes () else no ()
  | .seq _ => none

def guardThen (c : Option Value) (b : Unit → Option Value) : Option Value :=
  c.bind (fun v => if v = .int 1 then b () else none)

@[simp] theorem guardThen_some (c : Option Value) (b : Unit → Option Value) (r : Value) :
    guardThen c b = some r ↔ c = some (.int 1) ∧ b () = some r := by
  cases c with
  | none => simp [guardThen]
  | some v => by_cases h : v = .int 1 <;> simp [guardThen, h]


def andThen (a : Option Value) (b : Unit → Option Value) : Option Value :=
  match a with
  | some (.int n) => if n = 1 then b () else if n = 0 then some (.int 0) else none
  | _ => none

@[simp] theorem andThen_true (a : Option Value) (b : Unit → Option Value) :
    andThen a b = some (.int 1) ↔ a = some (.int 1) ∧ b () = some (.int 1) := by
  cases a with
  | none => simp [andThen]
  | some v =>
    cases v with
    | seq xs => simp [andThen]
    | int n => by_cases h : n = 1 <;> simp [andThen, h] <;> split <;> simp_all


def foldOpt (f : Nat → Value → Option Value) (initial : Value) : Nat → Option Value
  | 0 => some initial
  | n+1 => (foldOpt f initial n).bind (f n)

theorem fold_congr (f g : Nat → Value → Option Value)
    (h : ∀ i a, f i a = g i a) (initial : Value) (n : Nat) :
    foldOpt f initial n = foldOpt g initial n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [foldOpt, foldOpt, ih, funext (h n)]

theorem fold_invariant (f : Nat → Value → Option Value) (initial : Value) (bound : Nat)
    (inv : Nat → Value → Prop) (init : inv 0 initial)
    (step : ∀ i a, i < bound → inv i a → ∃ b, f i a = some b ∧ inv (i+1) b) :
    ∃ v, foldOpt f initial bound = some v ∧ inv bound v := by
  have aux : ∀ i, i ≤ bound → ∃ v, foldOpt f initial i = some v ∧ inv i v := by
    intro i
    induction i with
    | zero => intro _; exact ⟨initial, rfl, init⟩
    | succ i ih =>
      intro hi
      obtain ⟨a, ha, hia⟩ := ih (by omega)
      obtain ⟨b, hb, hib⟩ := step i a (by omega) hia
      exact ⟨b, by simp [foldOpt, ha, hb], hib⟩
  exact aux bound (Nat.le_refl bound)

theorem fold_typed {α : Type} (encode : α → Value)
    (f : Nat → Value → Option Value) (initial : α) (bound : Nat)
    (inv : Nat → α → Prop) (init : inv 0 initial)
    (step : ∀ i a, i < bound → inv i a →
      ∃ b, f i (encode a) = some (encode b) ∧ inv (i+1) b) :
    ∃ v, foldOpt f (encode initial) bound = some (encode v) ∧ inv bound v := by
  have aux : ∀ i, i ≤ bound →
      ∃ v, foldOpt f (encode initial) i = some (encode v) ∧ inv i v := by
    intro i
    induction i with
    | zero => intro _; exact ⟨initial, rfl, init⟩
    | succ i ih =>
      intro hi
      obtain ⟨a, ha, hia⟩ := ih (by omega)
      obtain ⟨b, hb, hib⟩ := step i a (by omega) hia
      exact ⟨b, by simp [foldOpt, ha, hb], hib⟩
  exact aux bound (Nat.le_refl bound)


def quant (universal : Bool) (lo hi : Int) (p : Int → Option Value) : Option Value :=
  let results := (List.range (hi-lo).toNat).map (fun j => p (lo + Int.ofNat j))
  let valid := results.all (fun r => r == some (.int 0) || r == some (.int 1))
  if valid then
    some (truth (if universal then results.all (· == some (.int 1)) else results.any (· == some (.int 1))))
  else none

theorem quant_congr (universal : Bool) (lo hi : Int) (p q : Int → Option Value)
    (h : ∀ j, p j = q j) : quant universal lo hi p = quant universal lo hi q := by
  rw [funext h]

@[simp] theorem quant_all_true (lo hi : Int) (p : Int → Option Value) :
    quant true lo hi p = some (.int 1) ↔
      ∀ j : Nat, j < (hi-lo).toNat → p (lo + Int.ofNat j) = some (.int 1) := by
  simp only [quant]
  let rs := (List.range (hi - lo).toNat).map (fun j => p (lo + Int.ofNat j))
  change (if rs.all (fun r => r == some (.int 0) || r == some (.int 1))
      then some (truth (rs.all (· == some (.int 1)))) else none) = some (.int 1) ↔ _
  have h : rs.all (· == some (.int 1)) = true ↔
      ∀ j : Nat, j < (hi-lo).toNat → p (lo + Int.ofNat j) = some (.int 1) := by
    simp [rs, List.all_eq_true]
  constructor
  · intro hv
    split at hv
    · simpa [truth, h] using hv
    · contradiction
  · intro hp
    have ht := h.mpr hp
    have hv : rs.all (fun r => r == some (.int 0) || r == some (.int 1)) = true := by
      rw [List.all_eq_true] at ht ⊢
      intro r hr
      simp [ht r hr]
    simp [hv, ht, truth]


inductive Expr where
  | lit (v : Value)
  | var (i : Nat)
  | un (op : Un) (a : Expr)
  | bin (op : Bin) (a b : Expr)
  | andE (a b : Expr)
  | ite (c yes no : Expr)
  | quantifier (universal : Bool) (lo hi : Expr) (slot : Nat) (predicate : Expr)
  | guard (condition body : Expr)
  | letE (i : Nat) (value body : Expr)
  | fold (count initial : Expr) (idx acc : Nat) (body : Expr)
  deriving Repr

def eval (env : Env) : Expr → Option Value
  | .lit v => some v
  | .var i => some (env i)
  | .un op a => (eval env a).bind (unary op)
  | .bin op a b => do
    let x ← eval env a
    let y ← eval env b
    binary op x y
  | .andE a b => andThen (eval env a) (fun _ => eval env b)
  | .ite c a b => do
    let v ← eval env c
    branch v (fun _ => eval env a) (fun _ => eval env b)
  | .quantifier universal lo hi slot pred => do
    let .int l ← eval env lo | none
    let .int h ← eval env hi | none
    quant universal l h (fun j => eval (update env slot (.int j)) pred)
  | .guard c b => guardThen (eval env c) (fun _ => eval env b)
  | .letE i a b => do
    let x ← eval env a
    eval (update env i x) b
  | .fold count initial idx acc body => do
    let a ← eval env initial
    let .int n ← eval env count | none
    foldOpt (fun i v => eval (update (update env idx (.int (Int.ofNat i))) acc v) body) a n.toNat

inductive Code where
  | halt
  | push (v : Value) (k : Code)
  | load (i : Nat) (k : Code)
  | un (op : Un) (k : Code)
  | bin (op : Bin) (k : Code)
  | andE (yes k : Code)
  | branch (yes no : Code)
  | quantifier (universal : Bool) (slot : Nat) (pred k : Code)
  | guard (body : Code)
  | bind (i : Nat) (body k : Code)
  | loop (idx acc : Nat) (body k : Code)
  deriving Repr

def single : Option (List Value) → Option Value
  | some [v] => some v
  | _ => none

def execute (env : Env) : Code → List Value → Option (List Value)
  | .halt, s => some s
  | .push v k, s => execute env k (v :: s)
  | .load i k, s => execute env k (env i :: s)
  | .un op k, a :: s => (unary op a).bind (fun v => execute env k (v :: s))
  | .un _ _, _ => none
  | .bin op k, b :: a :: s => (binary op a b).bind (fun v => execute env k (v :: s))
  | .bin _ _, _ => none
  | .andE yes k, .int n :: s => if n = 1 then execute env yes s else if n = 0 then execute env k (.int 0 :: s) else none
  | .andE _ _, _ => none
  | .branch a b, .int c :: s => if c ≠ 0 then execute env a s else execute env b s
  | .branch _ _, _ => none
  | .quantifier universal slot pred k, .int h :: .int l :: s =>
      (quant universal l h (fun j => single (execute (update env slot (.int j)) pred []))).bind (fun v => execute env k (v :: s))
  | .quantifier _ _ _ _, _ => none
  | .guard body, a :: s => if a = .int 1 then execute env body s else none
  | .guard _, [] => none
  | .bind i body k, a :: s =>
      (single (execute (update env i a) body [])).bind (fun v => execute env k (v :: s))
  | .bind _ _ _, _ => none
  | .loop idx acc body k, .int count :: initial :: s =>
      (foldOpt (fun i v => single (execute (update (update env idx (.int (Int.ofNat i))) acc v) body []))
        initial count.toNat).bind (fun v => execute env k (v :: s))
  | .loop _ _ _ _, _ => none

def compile : Expr → Code → Code
  | .lit v, k => .push v k
  | .var i, k => .load i k
  | .un op a, k => compile a (.un op k)
  | .bin op a b, k => compile a (compile b (.bin op k))
  | .andE a b, k => compile a (.andE (compile b k) k)
  | .ite c a b, k => compile c (.branch (compile a k) (compile b k))
  | .quantifier u l h slot pred, k => compile l (compile h (.quantifier u slot (compile pred .halt) k))
  | .guard c b, k => compile c (.guard (compile b k))
  | .letE i a b, k => compile a (.bind i (compile b .halt) k)
  | .fold n a idx acc body, k => compile a (compile n (.loop idx acc (compile body .halt) k))

theorem single_bind (v : Option Value) :
    single (v.bind (fun a => some [a])) = v := by
  cases v <;> rfl

theorem compile_correct (env : Env) (e : Expr) (k : Code) (s : List Value) :
    execute env (compile e k) s = (eval env e).bind (fun v => execute env k (v :: s)) := by
  induction e generalizing env k s with
  | lit v => rfl
  | var i => rfl
  | un op a ih =>
    simp only [compile, ih, execute, eval, Option.bind_assoc]
  | bin op a b iha ihb =>
    simp only [compile, iha, ihb, execute, eval, Option.bind_assoc]
    cases eval env a <;> cases eval env b <;> rfl
  | andE a b iha ihb =>
    simp only [compile, iha, eval]
    cases eval env a with
    | none => rfl
    | some v =>
      cases v with
      | seq xs => rfl
      | int n =>
        by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;> simp [execute, andThen, h1, h0, ihb]
  | ite c a b ihc iha ihb =>
    simp only [compile, ihc, eval, Option.bind_assoc]
    cases h : eval env c with
    | none => rfl
    | some v =>
      cases v with
      | seq xs => rfl
      | int n =>
        simp only [Option.some_bind, execute, branch]
        split <;> simp_all
  | quantifier u l h slot pred ihl ihh ihp =>
    simp only [compile, ihl, ihh, eval, Option.bind_assoc]
    cases hl : eval env l with
    | none => rfl
    | some v =>
      cases v with
      | seq xs =>
        cases eval env h with
        | none => rfl
        | some v => cases v <;> rfl
      | int lo =>
        cases hh : eval env h with
        | none => rfl
        | some w =>
          cases w with
          | seq xs => rfl
          | int hi => simp only [Option.some_bind, execute, ihp, single_bind]; rfl
  | guard c b ihc ihb =>
    simp only [compile, ihc, eval, guardThen, Option.bind_assoc]
    cases eval env c with
    | none => rfl
    | some v =>
      simp only [Option.some_bind, execute]
      split <;> try simp_all [ihb] <;> rfl
  | letE i a b iha ihb =>
    simp only [compile, iha, eval, Option.bind_assoc, execute, ihb, single_bind]
    cases eval env a <;> rfl
  | fold n a idx acc body ihn iha ihb =>
    simp only [compile, iha, ihn, eval, Option.bind_assoc]
    cases ha : eval env a with
    | none => rfl
    | some v =>
      cases hn : eval env n with
      | none => rfl
      | some c =>
        cases c with
        | seq xs => rfl
        | int count =>
          simp only [Option.some_bind, execute, ihb, single_bind]
          rfl

def run (env : Env) (e : Expr) : Option Value := single (execute env (compile e .halt) [])
theorem run_correct (env : Env) (e : Expr) : run env e = eval env e := by
  simp [run, compile_correct, execute, single_bind]

#print axioms guardThen_some
#print axioms andThen_true
#print axioms quant_congr
#print axioms quant_all_true
#print axioms index_nat
#print axioms fold_congr
#print axioms fold_invariant
#print axioms fold_typed
#print axioms single_bind
#print axioms compile_correct
#print axioms run_correct
end PrattleRich
