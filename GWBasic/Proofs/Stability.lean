import GWBasic.Proofs.Spec.Productivity
import GWBasic.Proofs.Core.Observation

/-! A cycle exposes a step before it can recurse. At depth n, the budget n
therefore already gives the final prefix, irrespective of replies. -/

namespace GWBasic.Proofs

open GWBasic.Core

variable {S T : Type}

private theorem resume_stable {left right : S → Execution} {f g : Nat}
    (ih : ∀ s n, n ≤ f → n ≤ g →
      takeEvents n ((left s).run f) = takeEvents n ((right s).run g))
    (x : Cycle S) (n : Nat) (hf : n ≤ f) (hg : n ≤ g) :
    takeEvents n ((resume left x).run f) = takeEvents n ((resume right x).run g) := by
  induction x generalizing n with
  | pure a =>
    cases a with
    | next => exact ih _ n hf hg
    | done => rfl
  | impure op k rest =>
    cases n with
    | zero => rfl
    | succ n => exact sameRequest op _ _ n (fun a => rest a n (by omega) (by omega))

theorem loop_stable (cycle : S → Cycle S) (s : S) (n f g : Nat)
    (hf : n ≤ f) (hg : n ≤ g) :
    takeEvents n ((loop cycle s).run f) = takeEvents n ((loop cycle s).run g) := by
  induction f generalizing s g n with
  | zero => cases Nat.eq_zero_of_le_zero hf; rfl
  | succ f ih =>
    cases g with
    | zero => cases Nat.eq_zero_of_le_zero hg; rfl
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        obtain ⟨a, unroll, again⟩ := Program.run_fix_succ
          (fun self s => resume self (tick cycle s)) f
        obtain ⟨b, unroll', again'⟩ := Program.run_fix_succ
          (fun self s => resume self (tick cycle s)) g
        unfold loop
        rw [unroll, unroll']
        exact sameRequest .step _ _ n fun _ =>
          resume_stable (left := a) (right := b) (f := f) (g := g)
            (fun s m lf lg => by rw [again, again']; exact ih s m g lf lg)
            (cycle s) n (by omega) (by omega)

/-- For loops, checking all depths at the canonical budget is necessary
and sufficient for agreement with independently chosen fuel budgets. -/
theorem loop_agree_iff (left : S → Cycle S) (right : T → Cycle T) (s : S) (t : T) :
    Agree (loop left s).run (loop right t).run ↔
      ∀ n, takeEvents n ((loop left s).run n) = takeEvents n ((loop right t).run n) := by
  constructor
  · intro h n
    obtain ⟨fp, fq, matchAll⟩ := h.1 n
    exact (loop_stable left s n n (max fp n) (Nat.le_refl _) (Nat.le_max_right _ _)).trans
      ((matchAll (max fp n) (max fq n) ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩).trans
        (loop_stable right t n (max fq n) n (Nat.le_max_right _ _) (Nat.le_refl _)))
  · intro same
    apply agree_iff_prefixes.mpr
    intro n
    refine ⟨n, n, ?_⟩
    rintro f g ⟨hf, hg⟩
    exact ⟨loop_complete left s f n hf,
      (loop_stable left s n f n hf (Nat.le_refl _)).trans
        ((same n).trans (loop_stable right t n n g (Nat.le_refl _) hg))⟩

end GWBasic.Proofs
