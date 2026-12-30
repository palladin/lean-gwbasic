import GWBasic.Proofs.Interactive.Addition.Finish

/-! Cancellation may require up to 63 left shifts before the leading bit is restored. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add
open_packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

verify_pc L.sumNormalize .. L.sumHalfSingle
verify_pc L.sumShift .. L.sumShift_32

private theorem shift (fuel e m : Nat) (code : s.get .X15 = widthCode p)
    (half : (s.get .X22).toNat = 2^(p.width+7)) (sign : s.get .X23 = signWord neg)
    (expo : (s.get .X14).toNat = e) (man : (s.get .X17).toNat = m)
    (hi : e ≤ 255) (fit : m < 2^(p.width+8)) (count : fuel ≤ 64)
    (progress : m = 0 ∨ 2^(64-fuel) ≤ m) (lo : n+80+9*fuel ≤ gas) :
    Done s (exec gas pc%L.sumShift s) n (Spec.MBF.finish p neg (normalize p fuel e m)) := by
  induction fuel generalizing e m gas s with
  | zero =>
    have hm : m = 0 := by
      have := (s.get .X17).isLt
      simp at progress
      omega
    obtain ⟨j,rfl⟩ := splitGas gas 2
    scan_pc L.sumShift .. L.sumShift_4
    rw [ite_eq_left (by simp [compared_eq]; rw [← BitVec.toNat_inj,man]; exact hm), normalize]
    exact (zero (s := compared s .X17 0) code neg (by omega)).before
      (Frame.refl.cmp (rs := []))
  | succ fuel ih =>
    rw [normalize]
    obtain ⟨j,rfl⟩ := splitGas gas 2
    scan_pc L.sumShift .. L.sumShift_4
    by_cases hm : m = 0
    · rw [ite_eq_left (by simp [compared_eq]; rw [← BitVec.toNat_inj,man]; exact hm), ite_eq_left (by simp [hm])]
      exact (zero (s := compared s .X17 0) code neg (by omega)).before
        (Frame.refl.cmp (rs := []))
    rw [ite_eq_right (by simp [compared_eq]; rw [← BitVec.toNat_inj,man]; exact hm)]
    let a := compared (compared s .X17 0) .X14 0
    have fa : Frame s a [] := Frame.refl.cmp.cmp
    obtain ⟨j,rfl⟩ := splitGas j 2
    scan_pc L.sumShift_8 .. L.sumShift_12
    by_cases he : e = 0
    · rw [ite_eq_left (by simp [compared_eq,get_compared]; rw [← BitVec.toNat_inj,expo]; exact he),
        ite_eq_left (by simp [he])]
      exact (zero (s := a) code neg (by omega)).before fa
    rw [ite_eq_right (by simp [compared_eq,get_compared]; rw [← BitVec.toNat_inj,expo]; exact he),
      ite_eq_right (by simp [he,hm])]
    let b := compared a .X17 (a.get .X22)
    have fb : Frame s b [] := fa.cmp
    obtain ⟨j,rfl⟩ := splitGas j 2
    scan_pc L.sumShift_16 .. L.sumShift_20
    by_cases test : m < 2^(p.width+7)
    · rw [ite_eq_right (by simp [compared_ge, get_compared, BitVec.le_def, half, man, test]),
        ite_eq_left test]
      obtain ⟨k,rfl⟩ := splitGas j 3
      scan_pc L.sumShift_24 .. L.sumShift_32
      let c := (b.put .X17 (s.get .X17 + s.get .X17)).put .X14 (s.get .X14 - 1)
      have fc : Frame s c [.X14,.X17] := ((fb.weaken (by decide)).put (by decide)).put (by decide)
      have small : 2*m < 2^(p.width+8) ∧ 2*m < 2^64 := by
        cases p <;> simp [Precision.width] at test ⊢ <;> omega
      have exp : (c.get .X14).toNat = e-1 := by
        simp only [c,get_put,ite_true]
        rw [BitVec.toNat_sub, expo]; change (2^64-1+e)%2^64 = _; omega
      have mag : (c.get .X17).toNat = 2*m := by
        simp only [c,get_put,ite_true,reduceCtorEq,ite_false]
        rw [BitVec.toNat_add, man]; omega
      have step : 2^(64-fuel) ≤ 2*m := by
        rw [show 64-fuel = 64-(fuel+1)+1 by omega, Nat.pow_succ]
        omega
      simp only [get_put,get_compared,reduceCtorEq,ite_false,BitVec.shiftLeft_zero]
      exact (ih (e-1) (2*m) (s := c) (gas := k) ((fc.reg _ (by decide)).trans code) (by rw [fc.reg _ (by decide), half]) ((fc.reg _ (by decide)).trans sign) exp mag (by omega)
        small.1 (by omega) (.inr step) (by omega)).before fc
    · rw [ite_eq_left (by simp [compared_ge, get_compared, BitVec.le_def, half, man]; omega),
        ite_eq_right test, BitVec.shiftLeft_zero]
      have num : Number p ⟨m,e⟩ b := ⟨code, by
        rw [← BitVec.toNat_inj, fb.reg _ (by decide), expo, expNat (e := ↑e) (by omega) (by omega)]
        simp, man⟩
      exact (rounded (n := n) (gas := j) num sign (.inr ⟨⟨Nat.le_of_not_gt test,fit⟩,by simp; omega,by simp; omega⟩)
        (by omega)).before fb

theorem normalizeRun {e m : Nat} (code : s.get .X15 = widthCode p)
    (sign : s.get .X23 = signWord neg)
    (expo : (s.get .X14).toNat = e) (man : (s.get .X17).toNat = m)
    (hi : e ≤ 255) (fit : m < 2^(p.width+8)) (lo : n+662 ≤ gas) :
    Done s (exec gas pc%L.sumNormalize s) n (Spec.MBF.finish p neg (normalize p 64 e m)) := by
  have next {g t} (fr : Frame s t [.X0,.X22]) (half : (t.get .X22).toNat = 2^(p.width+7))
      (bound : n+656 ≤ g) :
      Done s (exec g pc%L.sumShift t) n (Spec.MBF.finish p neg (normalize p 64 e m)) := by
    refine (shift 64 e m ((fr.reg _ (by decide)).trans code) half
      ((fr.reg _ (by decide)).trans sign) ?_ ?_ hi fit (by decide) ?_ (by omega)).before fr
    · rw [fr.reg _ (by decide), expo]
    · rw [fr.reg _ (by decide), man]
    · simp; omega
  obtain ⟨k,rfl⟩ := splitGas gas 6
  scan_pc L.sumNormalize .. L.sumNormalize_12
  cases p with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, get_put, code, widthCode]), more (step%L.sumHalfSingle _)]
    apply next
    · keep_registers
    · simp [get_put,get_compared,Precision.width]
    · omega
  | double =>
    rw [ite_eq_right (by simp [compared_eq, get_put, code, widthCode])]
    scan_pc L.sumNormalize_16 .. L.sumNormalize_20
    apply next
    · keep_registers
    · simp [get_put,get_compared,Precision.width]
    · omega

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
