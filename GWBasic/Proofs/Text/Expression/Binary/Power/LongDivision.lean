import GWBasic.Proofs.Text.Expression.Binary.Power.Quotient

/-! The dividend is fixed at 2^127. After 64 shifts the remainder is strictly less than the divisor, so X21 is the exact quotient. -/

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


abbrev regs : List XReg := .X20 :: writes

theorem step (h : (s.get .X20).toNat = i+1) :
    ∃ t, Frame s t [.X20] ∧ (t.get .X20).toNat = i ∧ Path 2 textpc%L.reciprocalNext s
      (if i ≠ 0 then textpc%L.reciprocalBit else textpc%L.reciprocalNext_8) t := by
  have bound := (s.get .X20).isLt
  have v : (s.get .X20 - 1).toNat = i := by
    rw [BitVec.toNat_sub,h,show (1:Word).toNat = 1 from rfl];omega
  have nz : ((s.get .X20 - 1) != 0) = true ↔ i ≠ 0 := by
    rw [bne_iff_ne,ne_eq,←BitVec.toNat_inj,v];rfl
  have p := steps% L.reciprocalNext .. L.reciprocalNext_4 from s
  simp only [get_put,ite_true,nz] at p
  refine ⟨_,Frame.refl.put (by decide),?_,p⟩
  rw [get_put,ite_eq_left rfl,v]

theorem loop (d : (s.get .X16).toNat = m) (rem : (s.get .X17).toNat = r)
    (quo : (s.get .X21).toNat = q) (count : (s.get .X20).toNat = i) (le : r < m)
    (len : i ≤ 64) (small : q < 2^(64-i)) (inv : (q*m+r)*2^i = 2^127) :
    ∃ t, Frame s t regs ∧ (t.get .X21).toNat = 2^127/m ∧ Path (9*i)
      (if i ≠ 0 then textpc%L.reciprocalBit else textpc%L.reciprocalNext_8)
      s textpc%L.reciprocalNext_8 t := by
  induction i generalizing s q r with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at inv
    rw [ite_eq_right (by decide)]
    refine ⟨s,.refl,?_,.refl⟩
    rw [quo];symm;apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul];omega
  | succ i ih =>
    rw [ite_eq_left (by omega)]
    have fits : q < 2^63 := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨u,fu,p,low,bound,eq⟩ := digit d rem quo fits le
    obtain ⟨t,ft,next,path⟩ := step ((congrArg BitVec.toNat (fu.reg .X20 (by decide))).trans count)
    have fr : Frame s t regs := (fu.weaken (by decide)).trans (ft.weaken (by decide))
    have top : (u.get .X21).toNat < 2^(64-i) := by
      rw [show 64-i = 64-(i+1)+1 by omega,Nat.pow_succ]
      omega
    have product : ((u.get .X21).toNat*m+(u.get .X17).toNat)*2^i = 2^127 := by
      rw [eq,Nat.mul_assoc,←Nat.pow_succ'];exact inv
    obtain ⟨v,fv,val,last⟩ := ih (s := t) (by rw [fr.reg _ (by decide),d])
      (by rw [ft.reg _ (by decide)]) (by rw [ft.reg _ (by decide)]) next low (by omega) top product
    exact ⟨v,fr.trans fv,val,((p.add path).add last).extend (by omega)⟩

end Reciprocal

end GWBasic.Proofs.Text.Expression.Binary.Power
