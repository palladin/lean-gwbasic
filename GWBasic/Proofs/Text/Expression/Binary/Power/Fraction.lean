import GWBasic.Proofs.Text.Expression.Binary.Power.Factor

/-! A full fractional exponent needs at most 32 square roots. An all-zero suffix stops at the instruction that restores the saved sign. -/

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

namespace Fraction
variable {bits : Nat}


theorem loop (hx : Normal x) (hy : Fits 128 y) (lhs : Acc s x) (rhs : Factor s y)
    (value : s.get .X3 = word bits i) (len : i ≤ 64) :
    ∃ t, Frame s t regs ∧ Acc t (fraction bits i y x) ∧ Path (727*i)
      (if word bits i ≠ 0 then textpc%L.powerRoot else textpc%L.powerReady)
      s textpc%L.powerReady t := by
  induction i using Nat.strongRecOn generalizing s x y with
  | ind i ih =>
    by_cases zero : word bits i = 0
    · rw [skip zero len,ite_eq_right (fun ne => ne zero)]
      exact ⟨s,.refl,lhs,Path.refl⟩
    rw [ite_eq_left zero]
    cases i with
    | zero => exact False.elim (zero (final bits))
    | succ i =>
      obtain ⟨t,ft,a,b,v,p⟩ := oneBit hx hy lhs rhs value (by omega)
      have norm : Normal (if bits.testBit i then product x (root y) else x) := by
        split
        · exact hx.product hy.normal.root
        · exact hx
      obtain ⟨u,fu,ans,q⟩ := ih i (by omega) norm hy.root a b v (by omega)
      rw [fraction]
      exact ⟨u,ft.trans fu,ans,(p.add q).extend (by omega)⟩

theorem run (hx : Normal x) (hy : Fits 128 y) (lhs : Acc s x) (rhs : Factor s y)
    (value : (s.get .X3).toNat = bits) (small : bits < 2^32) :
    ∃ t, Frame s t regs ∧ Acc t (if bits = 0 then x else fraction bits 32 y x) ∧
      Path 23266 textpc%L.powerFraction_4 s textpc%L.powerReady t := by
  have p := Path.step (textstep%L.powerFraction_4 s)
  have check : (s.get .X3 == 0) = true ↔ bits = 0 := by
    rw [beq_iff_eq,←BitVec.toNat_inj,value];rfl
  simp only [check] at p
  split
  · rename_i zero
    rw [ite_eq_left zero] at p
    exact ⟨s,.refl,lhs,p.extend (by decide)⟩
  · rename_i nz
    rw [ite_eq_right nz] at p
    have q := extendStep p (textstep%L.powerFraction_8 _)
    have init : s.get .X3 <<< (32 : Nat) = word bits 32 := by
      rw [←value,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    have neq : word bits 32 ≠ 0 := by
      rw [←init,ne_eq,←BitVec.toNat_inj,BitVec.toNat_shiftLeft,value,Nat.shiftLeft_eq]
      change _ ≠ 0;omega
    rw [init] at q
    have fr : Frame s (s.put .X3 (word bits 32)) [.X3] := Frame.refl.put (by decide)
    obtain ⟨t,ft,ans,r⟩ := loop hx hy (lhs.frame fr) (rhs.frame fr)
      (show (s.put .X3 (word bits 32)).get .X3 = word bits 32 by rw [get_put,ite_eq_left rfl]) (by decide)
    rw [ite_eq_left neq] at r
    exact ⟨t,(fr.weaken (by decide)).trans ft,ans,q.add r⟩

end Fraction

end GWBasic.Proofs.Text.Expression.Binary.Power
