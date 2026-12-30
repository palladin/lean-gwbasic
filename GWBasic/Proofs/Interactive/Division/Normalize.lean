import GWBasic.Proofs.Interactive.Division.Digits
import GWBasic.Proofs.Interactive.Addition.Finish

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic.Divide

open GWBasic.Core GWBasic.AArch64
open Spec.MBF
open_packed

variable {s : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

verify_pc L.normalizeQuotient .. L.normalizeQuotient_36

/-! If normalization lowers the exponent to zero, rounding can still
carry the significand into the smallest nonzero value. -/
private theorem afterRounding (num : Number p (x.rounded p true) s)
    (sign : s.get .X23 = signWord neg) (norm : Normal p x.m) (e : x.e = 0)
    (lo : n+6 ≤ gas) :
    Done s (exec gas pc%L.normalizeQuotient_28 s) n (Spec.MBF.finish p neg x) := by
  obtain ⟨valid,lower,upper⟩ := Rounding.rounded_normal (x := x) norm true
  obtain ⟨k,rfl⟩ := splitGas gas 2
  let a := compared s .X14 0
  have cmp : Frame s a [] := Frame.refl.cmp
  have exp : (s.get .X14).toNat = (x.rounded p true).e.toNat := by
    rw [num.exponent,expNat (by omega) (by omega)]
  scan_pc L.normalizeQuotient_28 .. L.normalizeQuotient_32
  by_cases z : (x.rounded p true).e = 0
  · rw [ite_eq_left (by simp [compared_eq]; rw [← BitVec.toNat_inj,exp,z]; rfl)]
    have out : Spec.MBF.finish p neg x = Spec.MBF.finish p neg ⟨0,0⟩ := by
      have eq : Spec.MBF.finish p neg ⟨0,0⟩ = (pack p false ⟨0,0⟩, false) := by cases p <;> cases neg <;> rfl
      rw [eq]
      simp [Spec.MBF.finish,pack,z]
    rw [out]
    exact (zero (s := a) num.code neg (by omega)).before cmp
  rw [ite_eq_right (by simp [compared_eq]; rw [← BitVec.toNat_inj,exp]; change (x.rounded p true).e.toNat ≠ 0; omega)]
  obtain ⟨j,rfl⟩ := splitGas k 1
  scan_pc L.normalizeQuotient_36 .. L.normalizeQuotient_36
  unfold Spec.MBF.finish
  dsimp only
  rw [ite_eq_right (by omega)]
  exact .ok (g := j) (by omega) (cmp.weaken (by decide)) (GWBasic.Proofs.Interactive.Entry.Conversion.packHolds (num.frame cmp)
    (.inr ⟨valid, by omega, by omega⟩) (aligned (x := x) norm)
    (fun eq => False.elim (valid.nonzero eq)) sign) rfl

private theorem underflow (num : Number p x s) (sign : s.get .X23 = signWord neg)
    (norm : Normal p x.m) (e : x.e = 0) (lo : n+35 ≤ gas) :
    Done s (exec gas pc%L.normalizeQuotient_24 s) n (Spec.MBF.finish p neg x) := by
  obtain ⟨j,rfl⟩ := splitGas gas 29
  let b := s.put .X30 pc%L.normalizeQuotient_28
  have call : Frame s b [.X30] := Frame.refl.put (by decide)
  obtain ⟨g,t,fuel,fr,out,run⟩ := Rounding.round (num.frame call) norm true j
  rw [show CPU.returnPC b .X30 = pc%L.normalizeQuotient_28 by simp [CPU.returnPC, b, get_put]; rfl] at run
  rw [more (step%L.normalizeQuotient_24 _)]
  change Done s (exec (j+28) (Rounding.entry true) b) n _
  rw [segment_exec run]
  have frame : Frame s t (.X30 :: mathRegs) :=
    (call.weaken (by decide)).trans (fr.weaken (by decide))
  exact (afterRounding out ((frame.reg _ (by decide)).trans sign) norm e (by omega)).before frame

private theorem shifted (num : Number p x s) (sign : s.get .X23 = signWord neg)
    (norm : Normal p x.m) (pos : 0 ≤ x.e) (hi : x.e ≤ 383) (lo : n+74 ≤ gas) :
    Done s (exec gas pc%L.normalizeQuotient_16 s) n (Spec.MBF.finish p neg x) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  have cmp : Frame s (compared s .X14 0) [] := Frame.refl.cmp
  have e : s.get .X14 = 0 ↔ x.e = 0 := by
    rw [eqZero,num.exponent,expNat pos hi]; omega
  scan_pc L.normalizeQuotient_16 .. L.normalizeQuotient_20
  by_cases z : x.e = 0
  · rw [ite_eq_right (by simp [compared_eq,e.mpr z])]
    exact (underflow (num.frame cmp) sign norm z (by omega : n+35 ≤ j)).before cmp
  rw [ite_eq_left (by simp [compared_eq]; exact mt e.mp z)]
  exact (roundedWide (num.frame cmp) sign (.inr ⟨norm,by omega,hi⟩) (by omega : n+72 ≤ j)).before cmp

theorem normalize {m : Nat} {e : Int} (code : s.get .X15 = widthCode p)
    (sign : s.get .X23 = signWord neg) (exp : s.get .X14 = BitVec.ofInt 64 e)
    (mant : (s.get .X17).toNat = m) (cap : (s.get .X22).toNat = 2^(p.width+7))
    (bounds : 2^(p.width+6) ≤ m ∧ m < 2^(p.width+8)) (pos : 0 < e) (hi : e ≤ 383)
    (lo : n+78 ≤ gas) :
    Done s (exec gas pc%L.normalizeQuotient s) n
      (Spec.MBF.finish p neg (if m < 2^(p.width+7) then ⟨2*m,e-1⟩ else ⟨m,e⟩)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  let a := compared s .X17 (s.get .X22)
  have fa : Frame s a [] := Frame.refl.cmp
  scan_pc L.normalizeQuotient .. L.normalizeQuotient_4
  simp only [compared_ge,BitVec.shiftLeft_zero,BitVec.le_def,decide_eq_true_eq,mant,cap]
  by_cases small : m < 2^(p.width+7)
  · rw [ite_eq_right (by omega),ite_eq_left small]
    obtain ⟨k,rfl⟩ := splitGas j 2
    scan_pc L.normalizeQuotient_8 .. L.normalizeQuotient_12
    simp only [BitVec.shiftLeft_zero,get_compared,get_put,reduceCtorEq,ite_false]
    let t := ((a.put .X17 (s.get .X17 + s.get .X17)).put .X14 (s.get .X14 - 1))
    have ft : Frame s t [.X14,.X17] := by unfold t a; keep_registers
    have num : Number p ⟨2*m,e-1⟩ t := by
      refine ⟨(ft.reg _ (by decide)).trans code,?_,?_⟩
      · simp only [t,get_put,ite_true,exp,Int.sub_eq_add_neg,BitVec.ofInt_add,
          BitVec.sub_eq_add_neg]
        rfl
      · simp only [t,get_put,ite_true,reduceCtorEq,ite_false,BitVec.toNat_add,mant]
        rw [Nat.mod_eq_of_lt (by cases p <;> simp [Precision.width] at small <;> omega)]
        omega
    have norm : Normal p (2*m) := by
      cases p <;> simp [Normal, Precision.width] at bounds small ⊢ <;> omega
    have sg := (ft.reg .X23 (by decide)).trans sign
    exact (shifted num sg norm (by dsimp; omega) (by dsimp; omega) (by omega : n+74 ≤ k)).before ft
  rw [ite_eq_left (by omega),ite_eq_right small]
  have num : Number p ⟨m,e⟩ a := ⟨code,exp,mant⟩
  exact (roundedWide num sign (.inr ⟨⟨by dsimp; omega,bounds.2⟩,pos,hi⟩) (by omega : n+72 ≤ j)).before fa

end Arithmetic.Divide
end_images

end GWBasic.Proofs.Interactive.Entry
