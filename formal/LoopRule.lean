/-
Prattle reference verification condition rule for pure, total loop bodies.
Every inductive step preserves invariant I and strictly decreases a natural
measure. Lean proves a finite execution reaches an invariant-satisfying
exit state. The actual VC generator uses the corresponding integer rule
(nonnegative while active). This model does not cover early returns or prove
the Python implementation of VC generation.
-/
set_option warningAsError true

namespace PrattleReference

inductive LoopRun {S : Type} (guard : S → Bool) (step : S → S) : S → S → Prop where
  | stop (s : S) : guard s = false → LoopRun guard step s s
  | next (s t : S) : guard s = true → LoopRun guard step (step s) t →
      LoopRun guard step s t

theorem loop_rule {S : Type} (guard : S → Bool) (step : S → S)
    (inv : S → Prop) (measure : S → Nat)
    (preserve : ∀ s, inv s → guard s = true → inv (step s))
    (decrease : ∀ s, inv s → guard s = true → measure (step s) < measure s)
    (s : S) (hs : inv s) :
    ∃ t, LoopRun guard step s t ∧ inv t ∧ guard t = false := by
  cases h : guard s with
  | false =>
    exact ⟨s, LoopRun.stop s h, hs, h⟩
  | true =>
    obtain ⟨t, run, hi, hg⟩ :=
      loop_rule guard step inv measure preserve decrease (step s) (preserve s hs h)
    exact ⟨t, LoopRun.next s t h run, hi, hg⟩
termination_by measure s
decreasing_by exact decrease s hs h

#print axioms loop_rule
end PrattleReference
