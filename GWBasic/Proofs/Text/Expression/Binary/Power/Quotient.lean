import GWBasic.Proofs.Text.Expression.Binary.Power.Fraction

/-! One step of binary long division. Comparing the remainder to its complement avoids overflowing a 64-bit register. -/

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

namespace Reciprocal
variable {q r : Nat}


abbrev writes : List XReg := [.X0,.X17,.X21]

theorem digit (divisor : (s.get .X16).toNat = m) (rem : (s.get .X17).toNat = r)
    (quo : (s.get .X21).toNat = q) (small : q < 2^63) (le : r < m) :
    ∃ t, Frame s t writes ∧ Path 7 textpc%L.reciprocalBit s textpc%L.reciprocalNext t ∧
      (t.get .X17).toNat < m ∧ (t.get .X21).toNat ≤ q*2+1 ∧
      (t.get .X21).toNat * m + (t.get .X17).toNat = (q*m+r)*2 := by
  have bound : m < 2^64 := divisor ▸ (s.get .X16).isLt
  have diff : (s.get .X16 - s.get .X17).toNat = m-r := by
    rw [BitVec.toNat_sub,divisor,rem];omega
  have p := steps% L.reciprocalBit .. L.reciprocalBit_12 from s
  simp only [compared_ge,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    Bool.not_eq_true',decide_eq_false_iff_not,BitVec.le_def,rem,diff] at p
  have double : (s.get .X21 <<< (1:Nat)).toNat = q*2 := by
    rw [BitVec.toNat_shiftLeft,quo,Nat.shiftLeft_eq];omega
  by_cases less : r < m-r
  · rw [ite_eq_left (by omega)] at p
    have path := extendStep p (textstep%L.reciprocalZero _)
    refine ⟨_,?_,path.extend (by decide),?_,?_,?_⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,double,
      BitVec.toNat_shiftLeft,rem,Nat.shiftLeft_eq]
    · omega
    · omega
    · rw [Nat.mul_right_comm q 2 m,Nat.add_mul];omega
  · rw [ite_eq_right (by omega)] at p
    have path := extendStep (extendStep (extendStep p (textstep%L.reciprocalBit_16 _)) (textstep%L.reciprocalBit_20 _)) (textstep%L.reciprocalBit_24 _)
    have put : ((s.get .X21 <<< (1:Nat)) + 1).toNat = q*2+1 := by
      rw [BitVec.toNat_add,double,show (1:Word).toNat = 1 from rfl];omega
    have rest : (s.get .X17 - (s.get .X16 - s.get .X17)).toNat = r*2-m := by
      rw [BitVec.toNat_sub,rem,diff];omega
    refine ⟨_,?_,path,?_,?_,?_⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,
      BitVec.shiftLeft_zero,put,rest]
    · omega
    · exact Nat.le_refl _
    · rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm q 2 m,Nat.add_mul];omega

end Reciprocal

end GWBasic.Proofs.Text.Expression.Binary.Power
