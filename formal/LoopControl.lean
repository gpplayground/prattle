/-
Machine-checked reference rules for the v0.2 control-flow extension.
The body is a total state transformer returning either break or continue.
They formalize the induction principle, not the executable Python VC engine.
-/
set_option warningAsError true

namespace PrattleReference

inductive Flow (S : Type) where
  | breakWith : S → Flow S
  | continueWith : S → Flow S

inductive ControlledRun {S : Type} (guard : S → Bool) (step : S → Flow S) : S → S → Prop where
  | stop (s : S) : guard s = false → ControlledRun guard step s s
  | breakNow (s t : S) : guard s = true → step s = .breakWith t → ControlledRun guard step s t
  | next (s u t : S) : guard s = true → step s = .continueWith u →
      ControlledRun guard step u t → ControlledRun guard step s t

theorem controlled_loop_rule {S : Type} (guard : S → Bool) (step : S → Flow S)
    (inv exit : S → Prop) (measure : S → Nat)
    (normalExit : ∀ s, inv s → guard s = false → exit s)
    (breakExit : ∀ s t, inv s → guard s = true → step s = .breakWith t → exit t)
    (backedge : ∀ s u, inv s → guard s = true → step s = .continueWith u →
                    inv u ∧ measure u < measure s)
    (s : S) (hs : inv s) :
    ∃ t, ControlledRun guard step s t ∧ exit t := by
  cases hg : guard s with
  | false => exact ⟨s, ControlledRun.stop s hg, normalExit s hs hg⟩
  | true =>
    cases hf : step s with
    | breakWith t => exact ⟨t, ControlledRun.breakNow s t hg hf, breakExit s t hs hg hf⟩
    | continueWith u =>
      have hu := backedge s u hs hg hf
      obtain ⟨t, hr, he⟩ := controlled_loop_rule guard step inv exit measure
        normalExit breakExit backedge u hu.1
      exact ⟨t, ControlledRun.next s u t hg hf hr, he⟩
termination_by measure s
decreasing_by exact (backedge s u hs hg hf).2

theorem range_induction (iterations : Nat) (I : Nat → Prop)
    (init : I 0) (preserve : ∀ k, k < iterations → I k → I (k+1)) :
    I iterations := by
  have h : ∀ k, k ≤ iterations → I k := by
    intro k
    induction k with
    | zero => intro _; exact init
    | succ k ih =>
      intro hk
      exact preserve k (by omega) (ih (by omega))
  exact h iterations (by omega)

theorem range_measure (k iterations : Nat) (h : k < iterations) :
    iterations - (k+1) < iterations - k := by omega

#print axioms controlled_loop_rule
#print axioms range_induction
#print axioms range_measure
end PrattleReference
