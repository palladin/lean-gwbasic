import GWBasic.AArch64.Batch
import GWBasic.Proofs.AArch64.Correctness

namespace GWBasic.AArch64.Model

open Core

def submit : State → List UInt8 → State
  | .input _ work, line | .running _ work, line => .running none (CPU.submit work line)

def batch : Batch.Driver State where
  initial := boot
  submit := submit
  step := cycleWith program .file fileSlice

end GWBasic.AArch64.Model

namespace GWBasic.AArch64.File

open Core Proofs

theorem step_spec (s t) (h : Represents s t) :
    Matches Represents (Model.batch.step s) (batch.step t) :=
  cycle_spec_for .file fileSlice s t h

theorem submitted {s t} (h : Represents s t) (row : List UInt8) :
    Represents (Model.submit s row) (submit t row) := by
  cases h with
  | input _ work | running work => exact .running (work.submit row)

theorem load_correspond (rows : Batch.Rows) (f g : Nat) {s t} (h : Represents s t) :
    Correspond f g ((Batch.load Model.batch rows s).run f) ((Batch.load batch rows t).run g) := by
  induction rows generalizing s t with
  | nil =>
    rw [Batch.load, Batch.load]
    exact Matches.resume (step_spec _ _ (submitted h _))
      (fun _ _ w => loop_correspond step_spec w f g)
  | cons row rest ih =>
    rw [Batch.load, Batch.load]
    exact Matches.resume (step_spec _ _ (submitted h _)) (fun _ _ w => ih w)

theorem model_file_correct (rows : Batch.Rows) :
    Agree (Batch.run Model.batch rows).run (Batch.run batch rows).run :=
  agree_of_correspond (fun f g => load_correspond rows f g initial_represents)

theorem runKraken_eq_model (rows : Batch.Rows) (fuel : Nat) :
    (Batch.run batch rows).run fuel = (Batch.run Model.batch rows).run fuel :=
  ((load_correspond rows fuel fuel initial_represents).same rfl).symm

end GWBasic.AArch64.File
