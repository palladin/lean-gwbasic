import GWBasic.Proofs.Interactive.Addition.Reduce
import GWBasic.Proofs.Interactive.Division.RunInteger
import GWBasic.Proofs.Interactive.Division.Float
import GWBasic.Proofs.Interactive.Expression.Save

/-! Arithmetic dispatch after reloading the saved operand. Both interpreters enter numericReduce
with the same numeric register layout. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Spec (Op Value)
open GWBasic.Proofs.Interactive.Entry.Flow.Expression (opWord)
open_packed

variable {m : CPU.State} {gas n : Nat} {op : Op}

verify_pc L.numericReduce .. L.numericReduce_20

private def destination : Op → Int64
  | .plus | .minus | .times => pc%L.sumTypes
  | .quotient | .modulo => pc%L.intDivide
  | .divide | .test _ => pc%L.sumFloat

private theorem selectOperator (tag : m.get .X8 = opWord op) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+6) pc%L.numericReduce m = exec g (destination op) t ∧
      Frame m t [] := by
  scan_pc L.numericReduce .. L.numericReduce_4
  by_cases first : ¬ (47 : Word) ≤ opWord op
  · rw [ite_eq_left (by simp only [compared_ge,tag,Bool.not_eq_true',decide_eq_false_iff_not]; exact first)]
    have eq : destination op = pc%L.sumTypes := by
      cases op <;> first | rfl | (exfalso; revert first; decide) |
        (rename_i rel; cases rel <;> revert first <;> decide)
    rw [eq]
    exact ⟨_,_,by omega,rfl,Frame.refl.cmp⟩
  rw [ite_eq_right (by simp [compared_ge,tag]; exact Classical.not_not.mp first)]
  scan_pc L.numericReduce_8 .. L.numericReduce_12
  by_cases second : opWord op = 92
  · rw [ite_eq_left (by simp [compared_eq,get_compared,tag,second])]
    have eq : destination op = pc%L.intDivide := by
      cases op <;> first | rfl | (exfalso; revert second; decide) |
        (rename_i rel; cases rel <;> revert second <;> decide)
    rw [eq]
    exact ⟨_,_,by omega,rfl,Frame.refl.cmp.cmp⟩
  rw [ite_eq_right (by simp [compared_eq,get_compared,tag]; exact second)]
  scan_pc L.numericReduce_16 .. L.numericReduce_20
  refine ⟨gas,compared (compared (compared m .X8 47) .X8 92) .X8 243,Nat.le_refl _,?_,Frame.refl.cmp.cmp.cmp⟩
  simp only [compared_eq,get_compared,tag]
  have eq : (if (!(opWord op == 243)) = true then (pc%L.sumFloat : Int64) else pc%L.intDivide) =
      destination op := by
    revert first second
    cases op <;> first | decide | (rename_i rel; cases rel <;> decide)
  rw [eq]

private theorem arithmetic {l r : Value} (left : Holds m l) (right : Arithmetic.Other m r)
    (tag : m.get .X8 = opWord op) (lo : n+1778 ≤ gas) :
    Arithmetic.Outcome m (exec gas (destination op) m) n (Spec.applyOp op l r) := by
  cases op with
  | plus => exact (Arithmetic.reduce (op := .plus) left right tag lo).outcome
  | minus => exact (Arithmetic.reduce (op := .minus) left right tag lo).outcome
  | times => exact (Arithmetic.reduce (op := .times) left right tag lo).outcome
  | quotient => exact Arithmetic.IntDivision.run (rem := false) left right tag (by omega)
  | modulo => exact Arithmetic.IntDivision.run (rem := true) left right tag (by omega)
  | divide => exact Arithmetic.Divide.run left right tag (by omega)
  | test rel => exact Arithmetic.compareRun (rel := rel) left right tag (by omega)

theorem numericReduce {l r : Value} (left : Holds m l) (right : Arithmetic.Other m r)
    (tag : m.get .X8 = opWord op) (lo : n+1784 ≤ gas) :
    Arithmetic.Outcome m (exec gas pc%L.numericReduce m) n (Spec.applyOp op l r) := by
  obtain ⟨i,rfl⟩ := splitGas gas 6
  obtain ⟨g,u,le,run,fr⟩ := selectOperator tag i
  rw [run]
  exact (arithmetic (left.frame fr) (right.frame fr) ((fr.reg _ (by decide)).trans tag)
    (by omega : n + 1778 ≤ g)).before fr

end Flow.Expression
end_images

end GWBasic.Proofs.Interactive.Entry
