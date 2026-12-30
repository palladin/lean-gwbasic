import GWBasic.Proofs.Interactive.Multiplication.Round

/-! Select the normal product, a product shifted left once, or zero. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic.Multiply

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF Spec.MBF.Product
open_packed

variable {s t : CPU.State} {p : Precision} {gas n m e : Nat} {neg other : Bool} {x y : Magnitude}

verify_pc L.productNormalize .. L.productWide

theorem normalizeRun (code : s.get .X15 = widthCode p)
    (a : s.get .X3 = signWord neg) (b : s.get .X23 = signWord other)
    (expo : (s.get .X14).toNat = e) (man : (s.get .X17).toNat = m)
    (threshold : (s.get .X20).toNat = cutoff p) (half : (s.get .X22).toNat = 2^(p.width+7))
    (top : e ≤ 510) (bounds : m = 0 ∨ 2^(p.width+6) ≤ m ∧ m < 2^(p.width+8))
    (lo : n+96 ≤ gas) :
    Done s (exec gas pc%L.productNormalize s) n
      (Spec.MBF.finish p (neg != other) (normalize p e m)) := by
  have next {g t} {k d : Nat} (fr : Frame s t [.X14,.X17])
      (mag : (t.get .X17).toNat = k) (exp : (t.get .X14).toNat = e-d)
      (norm : Normal p k) (pos : d < e) (bias : 128 ≤ d) (fuel : n+85 ≤ g) :
      Done s (exec g pc%L.productSign t) n
        (Spec.MBF.finish p (neg != other) ⟨guardBits k,(e:Int)-d⟩) := by
    refine (finishRun (x := ⟨k,(e:Int)-d⟩) ((fr.reg _ (by decide)).trans code)
      ((fr.reg _ (by decide)).trans a) ((fr.reg _ (by decide)).trans b)
      ?_ mag norm (by dsimp; omega) (by dsimp; omega) fuel).before fr
    rw [← BitVec.toNat_inj,exp]
    dsimp only
    rw [expNat (by omega) (by omega)]
    omega
  unfold normalize
  obtain ⟨j,rfl⟩ := splitGas gas 2
  scan_pc L.productNormalize .. L.productNormalize_4
  have isZero : s.get .X17 = 0#64 ↔ m = 0 := by rw [← BitVec.toNat_inj,man]; rfl
  by_cases z : m = 0
  · rw [ite_eq_left (by simp [compared_eq,isZero,z]),ite_eq_left (.inl z)]
    exact (zero (s := compared s .X17 0) code (neg != other) (by omega)).before
      (Frame.refl.cmp (rs := []))
  rw [ite_eq_right (by simp [compared_eq,isZero,z])]
  obtain ⟨j,rfl⟩ := splitGas j 2
  scan_pc L.productNormalize_8 .. L.productNormalize_12
  by_cases low : e < cutoff p
  · rw [ite_eq_left (by simp [compared_ge,get_compared,BitVec.le_def,threshold,expo,low]),
        ite_eq_left (.inr low),BitVec.shiftLeft_zero]
    exact (zero (gas := j) (n := n) (s := compared (compared s .X17 0) .X14 (s.get .X20))
      code (neg != other) (by omega)).before (Frame.refl.cmp.cmp (rs := []))
  rw [ite_eq_right (by simp [compared_ge,get_compared,BitVec.le_def,threshold,expo,low]),
      ite_eq_right (not_or.mpr ⟨z,low⟩)]
  obtain ⟨j,rfl⟩ := splitGas j 2
  scan_pc L.productNormalize_16 .. L.productNormalize_20
  simp only [get_compared,BitVec.shiftLeft_zero]
  have range := bounds.resolve_left z
  by_cases small : m < 2^(p.width+7)
  case neg =>
    rw [ite_eq_left (by simp [compared_ge,get_compared,BitVec.le_def,half,man]; omega),
        ite_eq_right small]
    obtain ⟨k,rfl⟩ := splitGas j 1
    rw [more (step%L.productWide _)]
    refine next (k := m) (d := 128) ?_ ?_ ?_ ⟨Nat.le_of_not_gt small,range.2⟩ ?_ (by decide) (by omega)
    · keep_registers
    · simp [get_put,get_compared,man]
    · simp [get_put,get_compared,BitVec.toNat_sub,expo]
      cases p <;> simp [cutoff,Precision.width] at low <;> omega
    · cases p <;> simp [cutoff,Precision.width] at low <;> omega
  rw [ite_eq_right (by simp [compared_ge,get_compared,BitVec.le_def,half,man,small]),
    ite_eq_left small]
  obtain ⟨j,rfl⟩ := splitGas j 2
  scan_pc L.productNormalize_24 .. L.productNormalize_28
  by_cases under : e < 130
  · rw [ite_eq_left (by simp [compared_ge,get_compared,BitVec.le_def,expo,under]),
        ite_eq_left under]
    refine (zero (neg := (neg != other)) ?_ (by omega)).before (rs := []) ?_
    · simp [get_compared,code]
    · keep_registers
  rw [ite_eq_right (by simp [compared_ge,get_compared,BitVec.le_def,expo,under]),ite_eq_right under]
  obtain ⟨k,rfl⟩ := splitGas j 3
  scan_pc L.productNormalize_32 .. L.productNormalize_40
  have norm : Normal p (m*2) := by
    cases p <;> simp [Normal,Precision.width] at range small ⊢ <;> omega
  refine next (k := m*2) (d := 129) ?_ ?_ ?_ norm (by omega) (by decide) (by omega)
  · keep_registers
  · have := norm.fits
    simp [get_put,get_compared,BitVec.toNat_add,man]; omega
  · simp [get_put,get_compared,BitVec.toNat_sub,expo]; omega

end Arithmetic.Multiply
end_images

end GWBasic.Proofs.Interactive.Entry
