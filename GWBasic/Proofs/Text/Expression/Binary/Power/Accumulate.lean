import GWBasic.Proofs.Text.Expression.Binary.Power.Paths

/-! One call to powerAccumulate produces the normalized product. It preserves the factor and returns via X30. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec (Value Evaluation)
open Spec.Power
variable {x y : Binary} {a b i j n m : Nat}

open Core AArch64 Interactive
open Control.Path (exec)
open Control.Path renaming more → silent
open Interactive.Entry (Frame compared get_put get_compared compared_eq compared_ge compared_lt tested_eq get_tested splitGas)
open Kraken.AArch64 (XReg)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {u v : Word} {rs : List XReg}


theorem accumulate (hx : Normal x) (hy : Normal y) (lhs : Acc s x) (rhs : Factor s y) :
    ∃ t, Frame s t [.X19,.X16,.X8] ∧ Acc t (product x y) ∧
      Path 8 textpc%L.powerAccumulate s (CPU.returnPC s .X30) t := by
  have p := steps% L.powerAccumulate .. L.powerAccumulate_16 from s
  simp only [compared_lt,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,lhs.m,lhs.e,rhs.m,rhs.e,
    decide_eq_true_eq,carry hx hy] at p
  by_cases c : 2^127 ≤ x.m*y.m
  · rw [ite_eq_left c] at p
    have q := extendStep (extendStep p (textstep%L.powerCarry _)) (textstep%L.powerCarry_4 _)
    simp only [CPU.returnPC,get_put,get_compared,ite_true,reduceCtorEq,ite_false] at q
    refine ⟨_,?_,⟨?_,?_⟩,q.extend (by decide)⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false, (high hx hy c).1,(high hx hy c).2]
  · rw [ite_eq_right c] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.powerAccumulate_20 _))
      (textstep%L.powerAccumulate_24 _)) (textstep%L.powerAccumulate_28 _)
    simp only [CPU.returnPC,get_put,get_compared,ite_true,reduceCtorEq,ite_false] at q
    refine ⟨_,?_,⟨?_,?_⟩,q⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,(low hx hy c).1,(low hx hy c).2]

end GWBasic.Proofs.Text.Expression.Binary.Power
