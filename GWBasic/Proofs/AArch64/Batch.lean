import GWBasic.AArch64.Batch
import GWBasic.Proofs.AArch64.Correctness

namespace GWBasic.AArch64.Model

open GWBasic.Core.Batch

def batchWith (gas : Nat) : Driver CPU.State where
  initial := {}
  submit := CPU.submit
  step := advance (CPU.transition .file program)
    (fun _ s => s) (fun _ s => s) (fun w => { w with pc := offset 1 }) gas none

def batch := batchWith fileSlice

end GWBasic.AArch64.Model

namespace GWBasic.AArch64.File

open GWBasic.Core GWBasic.Core.Batch GWBasic.Proofs

theorem step_spec (gas : Nat) (s t) (h : Workspace s t) :
    Matches Workspace ((Model.batchWith gas).step s) ((batchWith gas).step t) :=
  advance_spec .file Workspace (fun _ s => s) (fun _ t => t)
    (fun _ s => s) (fun _ t => t) (fun _ {_ _} h => h) (fun _ {_ _} h => h) gas none h

theorem load_correspond (rows : Rows) (f g : Nat) {s t} (h : Workspace s t) :
    Correspond f g ((load Model.batch rows s).run f) ((load batch rows t).run g) := by
  induction rows generalizing s t with
  | nil =>
    rw [load, load]
    exact Matches.resume (step_spec fileSlice _ _ (h.submit _))
      (fun _ _ w => loop_correspond (step_spec fileSlice) w f g)
  | cons row rest ih =>
    rw [load, load]
    exact Matches.resume (step_spec fileSlice _ _ (h.submit row)) (fun _ _ w => ih w)

theorem model_file_correct (rows : Rows) :
    Agree (run Model.batch rows).run (run batch rows).run :=
  agree_of_correspond (fun f g => load_correspond rows f g Workspace.initial)

theorem runKraken_eq_model (rows : Rows) (fuel : Nat) :
    (run batch rows).run fuel = (run Model.batch rows).run fuel :=
  ((load_correspond rows fuel fuel Workspace.initial).same rfl).symm

end GWBasic.AArch64.File
