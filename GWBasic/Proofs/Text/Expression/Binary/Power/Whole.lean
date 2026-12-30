import GWBasic.Proofs.Text.Expression.Binary.Power.Choose

/-! Induction on the number of remaining exponent bits accounts for the complete repeated-squaring loop and every taken and skipped multiply. -/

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


abbrev wholeRegs : List XReg := [.X7,.X17,.X14,.X30,.X19,.X16,.X8]

theorem wholeLoop (hx : Normal x) (hy : Normal y) (lhs : Acc s x) (rhs : Factor s y)
    (count : (s.get .X7).toNat = n) (room : n < 2^i) :
    ∃ t, Frame s t wholeRegs ∧ Acc t (whole y n x) ∧
      Path (21*i+1) textpc%L.powerInteger s textpc%L.powerFraction t := by
  induction i using Nat.strongRecOn generalizing s x y n with
  | ind i ih =>
    have p := Path.step (textstep%L.powerInteger s)
    have check : (s.get .X7 == 0) = true ↔ n = 0 := by
      rw [beq_iff_eq,←BitVec.toNat_inj,count];rfl
    simp only [check] at p
    rw [whole]
    by_cases zero : n = 0
    · rw [ite_eq_left zero] at p
      rw [dite_eq_left zero]
      exact ⟨s,.refl,lhs,p.extend (by omega)⟩
    · rw [ite_eq_right zero] at p
      rw [dite_eq_right zero]
      cases i with
      | zero => simp at room;omega
      | succ i =>
        obtain ⟨u,fu,val,q⟩ := choose hx hy lhs rhs count
        obtain ⟨v,fv,next,bits,r⟩ := square hy (rhs.frame fu)
        have small : n/2 < 2^i := by rw [Nat.pow_succ] at room;omega
        have digit : (v.get .X7).toNat = n/2 := by
          rw [bits,fu.reg _ (by decide),BitVec.toNat_ushiftRight,count,Nat.shiftRight_eq_div_pow]
        have norm : Normal (if n % 2 = 1 then product x y else x) := by
          split
          · exact hx.product hy
          · exact hx
        obtain ⟨t,ft,ans,loop⟩ := ih i (by omega) norm (hy.product hy) (val.frame fv) next digit small
        exact ⟨t,((fu.weaken (by decide)).trans (fv.weaken (by decide))).trans ft,ans,
          (((p.add q).add r).add loop).extend (by omega)⟩

end GWBasic.Proofs.Text.Expression.Binary.Power
