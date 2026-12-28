import GWBasic.Session.AArch64.Batch
import GWBasic.Session.AArch64.Correctness

namespace GWBasic.Session.Batch

open GWBasic.Session.AArch64 (Workspace)

theorem step_spec (gas : Nat) (s t) (h : Workspace s t) :
    Matches Workspace ((modelWith gas).step s) ((krakenWith gas).step t) :=
  AArch64.advance_spec .file Workspace (fun _ s => s) (fun _ t => t)
    (fun _ s => s) (fun _ t => t) (fun _ {_ _} h => h) (fun _ {_ _} h => h) gas none h

theorem load_correspond (rows : Rows) (f g : Nat) {s t} (h : Workspace s t) :
    Correspond f g ((load model rows s).run f) ((load kraken rows t).run g) := by
  induction rows generalizing s t with
  | nil =>
    rw [load, load]
    exact Matches.resume (step_spec slice _ _ (h.submit _))
      (fun _ _ w => loop_correspond (step_spec slice) w f g)
  | cons row rest ih =>
    rw [load, load]
    exact Matches.resume (step_spec slice _ _ (h.submit row)) (fun _ _ w => ih w)

theorem model_file_correct (rows : Rows) :
    Agree (run model rows).run (run kraken rows).run := by
  apply agree_iff_prefixes.mpr
  intro n
  exact ⟨n, n, fun f g h => (load_correspond rows f g Workspace.initial).prefixes n h.1 h.2⟩

theorem runKraken_eq_model (rows : Rows) (fuel : Nat) :
    (run kraken rows).run fuel = (run model rows).run fuel :=
  ((load_correspond rows fuel fuel Workspace.initial).same rfl).symm

end GWBasic.Session.Batch
