import GWBasic.Proofs.Interactive.Division.Result
import GWBasic.Proofs.Interactive.Expression.Save

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic.Comparison

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Value Evaluation Relation)
open Spec.MBF
open_packed

variable {s t : CPU.State} {gas n : Nat} {rel : Relation}

verify_pc L.compareValues .. L.trueValue_16

def boolean (condition : Bool) : Evaluation Value :=
  .ok (.integer (if condition then -1 else 0))

def answerPC (value : Bool) : Int64 := if value then pc%L.trueValue else pc%L.falseValue

/-- The comparison does not disturb X8. In NEXT that register
holds the address of the counter frame. -/
abbrev changed : List XReg := [.X14,.X15,.X17,.X23]

inductive Decision (s : CPU.State) (run : RunTrace) (n : Nat) (b : Bool) : Prop where
  | ok {g : Nat} {t : CPU.State} (lo : n ≤ g) (fr : Frame s t changed)
      (val : Holds t (.integer (if b then -1 else 0))) (step : run = exec g pc%L.atomReady t)

theorem Decision.before {run b} (d : Decision t run n b) (fr : Frame s t []) :
    Decision s run n b := by
  cases d with
  | ok lo ft val step => exact .ok lo ((fr.weaken (by decide)).trans ft) val step

theorem Decision.outcome {run b} (d : Decision s run n b) : Outcome s run n (boolean b) := by
  cases d with
  | ok lo ft val step => exact .ok lo (ft.weaken (by decide)) val step

theorem answer (s : CPU.State) (b : Bool) (lo : n+6 ≤ gas) :
    Decision s (exec gas (answerPC b) s) n b := by
  obtain ⟨k,rfl⟩ := splitGas gas 6
  cases b with
  | false =>
    rw [answerPC,ite_eq_right (by decide)]
    scan_pc L.falseValue .. L.falseValue_4
    scan_pc L.sumZero .. L.sumZero_12
    refine .ok (g := k) (by omega) ?_ ?_ rfl
    · keep_registers
    · simp [Holds,get_put,Value.negative,signWord]
  | true =>
    rw [answerPC,ite_eq_left rfl]
    scan_pc L.trueValue .. L.trueValue_16
    refine .ok (g := k+1) (by omega) ?_ ?_ rfl
    · keep_registers
    · simp [Holds,get_put,Value.negative,signWord]

/-- Each ordering accepts three of the six relation codes. -/
def relationPC : Ordering → Int64
  | .lt => pc%L.lesserValue
  | .eq => pc%L.compareValues_36
  | .gt => pc%L.greaterValue

private def fallback : Ordering → Int64
  | .lt => pc%L.lesserValue_24
  | .eq => pc%L.compareValues_60
  | .gt => pc%L.falseValue

private def accepted : Ordering → List Test.Case
  | .lt => [⟨.eq,60,pc%L.trueValue⟩,⟨.eq,121,pc%L.trueValue⟩,⟨.eq,122,pc%L.trueValue⟩]
  | .eq => [⟨.eq,61,pc%L.trueValue⟩,⟨.eq,121,pc%L.trueValue⟩,⟨.eq,123,pc%L.trueValue⟩]
  | .gt => [⟨.eq,62,pc%L.trueValue⟩,⟨.eq,123,pc%L.trueValue⟩,⟨.eq,122,pc%L.trueValue⟩]

private theorem table (o : Ordering) : Test.Chain .X5 (fallback o) (relationPC o) (accepted o) := by
  cases o with
  | lt => rw [relationPC]; scan_chain L.lesserValue to L.lesserValue_24
  | eq => rw [relationPC]; scan_chain L.compareValues_36 to L.compareValues_60
  | gt => rw [relationPC]; scan_chain L.greaterValue to L.falseValue

private theorem select (o : Ordering) (rel : Relation) :
    Test.select (fallback o) (Flow.Expression.opWord (.test rel)) (accepted o) =
      if rel.holds o then pc%L.trueValue else fallback o := by
  cases o <;> cases rel <;> decide

theorem decideRelation (o : Ordering) (tag : s.get .X5 = Flow.Expression.opWord (.test rel))
    (lo : n+13 ≤ gas) :
    Decision s (exec gas (relationPC o) s) n (rel.holds o) := by
  have count : (accepted o).length * 2 = 6 := by cases o <;> rfl
  obtain ⟨k,rfl⟩ := splitGas gas 6
  obtain ⟨g,t,left,fr,run⟩ := (table o).run s k
  rw [count,tag,select] at run
  rw [run]
  cases eq : rel.holds o with
  | true => exact (answer t true (by omega : n+6 ≤ g)).before fr
  | false =>
    rw [ite_eq_right (by decide)]
    obtain ⟨j,rfl⟩ := splitGas g 1
    cases o with
    | gt => exact (answer t false (by omega : n+6 ≤ j+1)).before fr
    | lt =>
      rw [fallback,more (step%L.lesserValue_24 _)]
      exact (answer t false (by omega : n+6 ≤ j)).before fr
    | eq =>
      rw [fallback,more (step%L.compareValues_60 _)]
      exact (answer t false (by omega : n+6 ≤ j)).before fr

end Arithmetic.Comparison
end_images

end GWBasic.Proofs.Interactive.Entry
