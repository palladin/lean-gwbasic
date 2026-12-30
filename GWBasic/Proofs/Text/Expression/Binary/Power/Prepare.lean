import GWBasic.Proofs.Text.Expression.Binary.Power.Digits

/-! Select the correct 128-bit radicand from the parity of the signed exponent. Arithmetic right shift rounds half of a negative exponent down. -/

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

namespace Root
open Interactive.Entry.Arithmetic.Multiply (highProduct_toNat)


def input (x : Binary) : Nat := x.m <<< (if x.e % 2 == 0 then 63 else 64)

theorem parity (x : Binary) : ((exp x &&& 1) == 0) = true ↔ (x.e % 2 == 0) = true := by
  rw [bitZero,exp,BitVec.toNat_ofInt,beq_iff_eq]
  omega

theorem half (hx : Fits 128 x) : (exp x).sshiftRight 1 = BitVec.ofInt 64 (x.e / 2) := by
  have ⟨_,lo,hi⟩ := hx
  rw [BitVec.sshiftRight_eq,exp,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),
    Int.shiftRight_eq_div_pow]
  rfl

theorem prepare (hx : Normal x) (rhs : Factor s x) :
    ∃ t, Frame s t [.X5,.X17] ∧ Radicand t (input x) ∧
      Path 5 textpc%L.powerRoot s textpc%L.rootOdd t := by
  have p := steps% L.powerRoot .. L.powerRoot_8 from s
  simp only [tested_eq,get_put,reduceCtorEq,ite_false,rhs.e,Bool.not_eq_true',
    Bool.eq_iff_iff.mpr (parity x),Bool.eq_false_iff,ne_eq] at p
  by_cases even : (x.e % 2 == 0) = true
  · rw [ite_eq_right (fun h => h even)] at p
    have q := extendStep (extendStep p (textstep%L.powerRoot_12 _)) (textstep%L.powerRoot_16 _)
    refine ⟨_,?_,⟨?_,?_⟩,q⟩
    · keep_registers
    all_goals
      simp only [get_put,get_tested,ite_true,reduceCtorEq,ite_false,rhs.m,
        BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,hx.word,input,ite_eq_left even,
        Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq] <;> omega
  · rw [ite_eq_left even] at p
    refine ⟨_,?_,⟨?_,?_⟩,p.extend (by decide)⟩
    · keep_registers
    all_goals
      simp only [get_put,get_tested,ite_true,reduceCtorEq,ite_false,rhs.m,hx.word,
        input,ite_eq_right even,Nat.shiftLeft_eq,show (0:Word).toNat = 0 from rfl] <;> omega

end Root

end GWBasic.Proofs.Text.Expression.Binary.Power
