import GWBasic.Proofs.Interactive.Addition.Finish

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Spec (Value Evaluation)
open Spec.MBF
open_packed

variable {s t : CPU.State} {n : Nat}

/-- A numeric operation can finish normally, print a recoverable warning,
or transfer to the BASIC overflow handler before evaluating its continuation. -/
inductive Outcome (s : CPU.State) (run : RunTrace) (budget : Nat) :
    Evaluation Value → Prop where
  | ok {g : Nat} {t : CPU.State} {v : Value} (lo : budget ≤ g) (fr : Frame s t regs)
      (val : Holds t v) (step : run = exec g pc%L.atomReady t) : Outcome s run budget (.ok v)
  | overflow {g : Nat} {t : CPU.State} (lo : budget ≤ g) (fr : Frame s t regs)
      (step : run = exec g pc%L.overflow t) : Outcome s run budget (.error .overflow)
  | warning {g : Nat} {t : CPU.State} {v : Value} (lo : budget ≤ g) (fr : Frame s t (.X13 :: regs))
      (col : t.get .X13 = 0) (val : Holds t v)
      (step : run = Spec.emit "Overflow\r\n" (exec g pc%L.atomReady t)) :
      Outcome s run budget (.overflow (.ok v))
  | zero {g : Nat} {t : CPU.State} {v : Value} (lo : budget ≤ g) (fr : Frame s t (.X13 :: regs))
      (col : t.get .X13 = 0) (val : Holds t v)
      (step : run = Spec.emit "Division by zero\r\n" (exec g pc%L.atomReady t)) :
      Outcome s run budget (.divisionByZero (.ok v))

theorem Outcome.before {run answer rs} (h : Outcome t run n answer)
    (fr : Frame s t rs) (sub : rs ⊆ regs := by decide) : Outcome s run n answer := by
  cases h with
  | ok lo ft val step => exact .ok lo ((fr.weaken sub).trans ft) val step
  | overflow lo ft step => exact .overflow lo ((fr.weaken sub).trans ft) step
  | warning lo ft col val step =>
    exact .warning lo (((fr.weaken sub).weaken (by decide)).trans ft) col val step
  | zero lo ft col val step =>
    exact .zero lo (((fr.weaken sub).weaken (by decide)).trans ft) col val step

def result (pair : Value × Bool) : Evaluation Value :=
  if pair.2 then .overflow (.ok pair.1) else .ok pair.1

theorem Done.outcome {run pair} (h : Done s run n pair) : Outcome s run n (result pair) := by
  cases h with
  | ok lo fr val step => exact .ok lo fr val step
  | warning lo fr col val step => exact .warning lo fr col val step

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
