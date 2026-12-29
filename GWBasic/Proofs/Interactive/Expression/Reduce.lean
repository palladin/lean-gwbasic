import GWBasic.Proofs.Interactive.Addition.Reduce
import GWBasic.Proofs.Interactive.Division.RunInteger
import GWBasic.Proofs.Interactive.Division.Float
import GWBasic.Proofs.Interactive.Expression.Push
import GWBasic.Proofs.Interactive.Expression.Top

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Spec (Code Op Value)
open Packed

variable {p : Spec.Cursor} {m : CPU.State} {gas n : Nat} {xs : Code} {op : Op}

verify_pc L.sumReduce_52 .. L.sumReduce_72

private def destination : Op → Int64
  | .plus | .minus | .times => pc%L.sumTypes
  | .quotient | .modulo => pc%L.intDivide
  | .divide | .test _ => pc%L.sumFloat

private theorem selectOperator (tag : m.get .X8 = opWord op) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+6) pc%L.sumReduce_52 m = exec g (destination op) t ∧
      Frame m t [] := by
  execute_pc L.sumReduce_52 .. L.sumReduce_56
  by_cases first : ¬ (47 : Word) ≤ opWord op
  · rw [ite_eq_left (by simp only [compared_ge,tag,Bool.not_eq_true',decide_eq_false_iff_not]; exact first)]
    have eq : destination op = pc%L.sumTypes := by
      cases op <;> first | rfl | (exfalso; revert first; decide) |
        (rename_i rel; cases rel <;> revert first <;> decide)
    rw [eq]
    exact ⟨_,_,by omega,rfl,Frame.refl.cmp⟩
  rw [ite_eq_right (by simp [compared_ge,tag]; exact Classical.not_not.mp first)]
  execute_pc L.sumReduce_60 .. L.sumReduce_64
  by_cases second : opWord op = 92
  · rw [ite_eq_left (by simp [compared_eq,get_compared,tag,second])]
    have eq : destination op = pc%L.intDivide := by
      cases op <;> first | rfl | (exfalso; revert second; decide) |
        (rename_i rel; cases rel <;> revert second <;> decide)
    rw [eq]
    exact ⟨_,_,by omega,rfl,Frame.refl.cmp.cmp⟩
  rw [ite_eq_right (by simp [compared_eq,get_compared,tag]; exact second)]
  execute_pc L.sumReduce_68 .. L.sumReduce_72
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

theorem reduceOperator : Reduce := by
  intro s p stop st xs m gas budget left right op h val ready base enough rest finish next
  obtain ⟨j,rfl⟩ := splitGas gas 108
  obtain ⟨k,t,le,step,ctx,l,r,tag⟩ := prepareReduce h val ready j
  obtain ⟨i,rfl⟩ := splitGas k 6
  obtain ⟨g,u,lo,run,fr⟩ := selectOperator tag i
  rw [step,run]
  have out := arithmetic (l.frame fr) (r.frame fr) ((fr.reg _ (by decide)).trans tag)
    (by omega : budget + cost xs + 300 + 1778 ≤ g)
  have c := ctx.keep fr
  generalize Spec.applyOp op left right = result at out ⊢
  cases out with
  | ok fuel ft ans go =>
    rw [go]
    exact next (col := s.column) (c.keep ft) ans fuel
  | overflow fuel ft go =>
    rw [go]
    exact diagnostic .overflow (c.status.keep ft) (by omega)
  | warning fuel ft col ans go | zero fuel ft col ans go =>
    rw [go]
    apply Match.output
    exact next (col := 0) (c.zero ft col) ans fuel

theorem operators : Operators := ⟨pushOperator, reduceOperator, finishGroup⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
