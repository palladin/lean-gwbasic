import GWBasic.Spec.Session
import GWBasic.Spec.Batch
import GWBasic.Proofs.Core.Program
import GWBasic.Core.Observation

/-! A statement or keyboard cycle always exposes a step, even for
10 GOTO 10. The argument does not depend on instruction execution. -/

namespace GWBasic.Proofs

open GWBasic.Core
open GWBasic.Core.Batch

private theorem resume_complete (f : Nat) (self : σ → Execution)
    (ih : ∀ s n, n ≤ f → Complete (takeEvents n ((self s).run f)))
    (x : Cycle σ) (n : Nat) (bound : n ≤ f) :
    Complete (takeEvents n ((resume self x).run f)) := by
  induction x generalizing n with
  | pure a =>
    cases a with
    | next => exact ih _ _ bound
    | done => cases n <;> exact True.intro
  | impure op k rest =>
    cases n with
    | zero => exact True.intro
    | succ n => exact fun a => rest a n (by omega)

theorem loop_complete (step : σ → Cycle σ) (s : σ) (f n : Nat) (h : n ≤ f) :
    Complete (takeEvents n ((loop step s).run f)) := by
  induction f generalizing n s with
  | zero => cases Nat.eq_zero_of_le_zero h; exact True.intro
  | succ f ih =>
    cases n with
    | zero => exact True.intro
    | succ n =>
      obtain ⟨self, unroll, recur⟩ :=
        Program.run_fix_succ (fun self s => resume self (tick step s)) f
      unfold loop
      rw [unroll]
      exact fun _ => resume_complete f self
        (fun s m hm => by rw [recur]; exact ih s m hm) (step s) n (by omega)

theorem session_productive (s : Spec.Session.State) : Productive (Spec.Session.run s).run :=
  fun n => ⟨n, fun f h => loop_complete Spec.Session.cycle s f n h⟩

private theorem load_complete (d : Driver σ) (rows : Rows) (s : σ) (f n : Nat) (h : n ≤ f) :
    Complete (takeEvents n ((load d rows s).run f)) := by
  induction rows generalizing s n with
  | nil =>
    rw [load]
    exact resume_complete _ _ (fun s => loop_complete d.step s f) _ n h
  | cons _ rest ih =>
    rw [load]
    exact resume_complete _ _ ih _ n h

theorem file_productive (rows : Rows) : Productive (Batch.run Spec.batch rows).run :=
  fun n => ⟨n, fun f h => load_complete Spec.batch rows Spec.batch.initial f n h⟩

end GWBasic.Proofs
