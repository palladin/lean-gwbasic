import GWBasic.Proofs.Text.Expression.Binary.Power.Accumulate

/-! Each square shifts X7 to the next integer bit. X16 and X8 keep the accumulated power. -/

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


theorem square (h : Normal x) (rhs : Factor s x) :
    ∃ t, Frame s t [.X7,.X19,.X17,.X14] ∧ Factor t (product x x) ∧
      t.get .X7 = s.get .X7 >>> (1 : Nat) ∧ Path 9 textpc%L.squareFactor s textpc%L.powerInteger t := by
  have p := steps% L.squareFactor .. L.squareFactor_20 from s
  simp only [compared_lt,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    rhs.m,rhs.e,decide_eq_true_eq,carry h h] at p
  by_cases c : 2^127 ≤ x.m*x.m
  · rw [ite_eq_left c] at p
    have q := extendStep (extendStep p (textstep%L.squareCarry _)) (textstep%L.squareCarry_4 _)
    simp only [get_compared,get_put,ite_true,reduceCtorEq,ite_false] at q
    refine ⟨_,?_,⟨?_,?_⟩,?_,q.extend (by decide)⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,(high h h c).1,(high h h c).2]
  · rw [ite_eq_right c] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.squareFactor_24 _)) (textstep%L.squareFactor_28 _)) (textstep%L.squareFactor_32 _)
    simp only [get_compared,get_put,ite_true,reduceCtorEq,ite_false] at q
    refine ⟨_,?_,⟨?_,?_⟩,?_,q⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,(low h h c).1,(low h h c).2]

end GWBasic.Proofs.Text.Expression.Binary.Power
