import GWBasic.Proofs.Interactive.Addition.Bounds

/-! The alignment loop doubles a divisor at most 63 times. Farther operands contribute only a sticky bit. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add
open_packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

verify_pc L.sumAlign .. L.sumDistant_4

private theorem power {d j : Nat} (count : (s.get .X7).toNat = d)
    (div : (s.get .X19).toNat = 2^j) (hi : j+d < 64) (gas : Nat) :
    ∃ t, exec (gas+2+5*d) pc%L.sumPower s = exec gas pc%L.sumDivide t ∧
      Frame s t [.X7,.X19] ∧ (t.get .X19).toNat = 2^(j+d) := by
  induction d generalizing j s with
  | zero =>
    scan_pc L.sumPower .. L.sumPower_4
    rw [ite_eq_left (by simp [compared_eq]; rw [← BitVec.toNat_inj,count]; rfl)]
    exact ⟨_,rfl,Frame.refl.cmp,div⟩
  | succ d ih =>
    rw [show gas+2+5*(d+1) = gas+2+5*d+5 by omega]
    scan_pc L.sumPower .. L.sumPower_4
    rw [ite_eq_right (by simp [compared_eq]; rw [← BitVec.toNat_inj,count]; simp)]
    scan_pc L.sumPower_8 .. L.sumPower_16
    let a := ((compared s .X7 0).put .X19 (s.get .X19+s.get .X19)).put .X7 (s.get .X7-1)
    have fr : Frame s a [.X7,.X19] := by unfold a; keep_registers
    have d' : (a.get .X7).toNat = d := by
      simp [a,get_put,BitVec.toNat_sub,count]; omega
    have div' : (a.get .X19).toNat = 2^(j+1) := by
      have small : 2^(j+1) < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
      simp [a,get_put,BitVec.toNat_add,div,Nat.pow_succ] at small ⊢
      omega
    obtain ⟨t,run,ft,res⟩ := ih d' div' (by omega)
    simp only [get_compared,get_put,reduceCtorEq,ite_false,BitVec.shiftLeft_zero]
    rw [show j+1+d = j+(d+1) by omega] at res
    exact ⟨t,run,fr.trans ft,res⟩

abbrev alignRegs : List XReg := [.X7,.X19,.X20,.X21]

private theorem nonzero (w : Word) : (w != 0) = (w.toNat != 0) := by
  by_cases h : w = 0#64
  · subst w; rfl
  · have ne : w.toNat ≠ 0 := mt eqZero.mpr h
    apply Bool.eq_iff_iff.mpr
    simp [h,ne]

theorem alignRun {e f b : Nat} (high : (s.get .X14).toNat = e)
    (low : (s.get .X7).toNat = f) (order : f ≤ e) (man : (s.get .X16).toNat = b) (gas : Nat) :
    let r := Spec.MBF.Add.align b (e-f)
    ∃ g t, gas ≤ g ∧ exec (gas+324) pc%L.sumAlign s = exec g pc%L.sumAligned t ∧
      Frame s t alignRegs ∧ (t.get .X20).toNat = r.1 ∧ (t.get .X21 != 0) = r.2 := by
  have diff : (s.get .X14 - s.get .X7).toNat = e-f := by
    have := (s.get .X14).isLt
    rw [BitVec.toNat_sub,high,low]; omega
  unfold Spec.MBF.Add.align
  dsimp only
  scan_pc L.sumAlign .. L.sumAlign_8
  by_cases far : e-f ≥ 64
  · rw [ite_eq_left (by simp [compared_ge,get_put,BitVec.le_def,diff]; omega),ite_eq_left far]
    scan_pc L.sumDistant .. L.sumDistant_4
    refine ⟨_,_,by omega,rfl,?_,?_,?_⟩
    · keep_registers
    · simp [get_put]
    · rw [nonzero]; simp [get_put,get_compared,man]
  rw [ite_eq_right (by simp [compared_ge,get_put,BitVec.le_def,diff]; omega),ite_eq_right far,
    more (step%L.sumAlign_12 _)]
  let a := (compared (s.put .X7 (s.get .X14-s.get .X7)) .X7 64).put .X19 1
  have fr : Frame s a [.X7,.X19] := by unfold a; keep_registers
  obtain ⟨j,eq⟩ : ∃ j, gas+320 = j+3+2+5*(e-f) := ⟨gas+315-5*(e-f),by omega⟩
  obtain ⟨u,run,fu,div⟩ := power (j := 0) (s := a) (d := e-f)
    (by simp [a,get_put,get_compared,diff]) (by simp [a,get_put]) (by omega) (j+3)
  rw [Nat.zero_add] at div
  rw [BitVec.shiftLeft_zero,eq]
  change ∃ g t, gas ≤ g ∧ exec _ pc%L.sumPower a = exec g pc%L.sumAligned t ∧ _
  rw [run]
  scan_pc L.sumDivide .. L.sumDivide_8
  have val := fr.trans fu
  have mag : (u.get .X16).toNat = b := by rw [val.reg _ (by decide),man]
  refine ⟨_,_,by omega,rfl,?_,?_,?_⟩
  · refine (val.weaken (by decide)).trans ?_; keep_registers
  · simp [get_put,BitVec.toNat_udiv,mag,div]
  · rw [nonzero]
    simp only [get_put,ite_true,reduceCtorEq,ite_false,mod_msub,mag,div]

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
