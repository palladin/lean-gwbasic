import GWBasic.Proofs.Interactive.Packed.ShiftLow
import GWBasic.Proofs.Interactive.Packed.RoundChoice

/-! Complete correspondence of the normalise subroutine with
MBF.fromNat on the integer held in X21:X17, including zero. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
variable {s t : CPU.State} {prec : Precision} {x : Magnitude}

open Spec.MBF (fromNat)

namespace Normalize

private theorem discard (code : s.get .X15 = widthCode prec) (one : s.get .X0 = 1) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.fitPrecision s = exec g pc%L.discardLow t ∧
      Frame s t [.X17, .X20] ∧ (t.get .X17).toNat =
        (s.get .X17).toNat / 2^(56-prec.width) := by
  scan_pc L.fitPrecision .. L.fitPrecision_4
  cases prec with
  | single =>
    rw [ite_eq_right (by simp [compared_eq, code, widthCode])]
    scan_pc L.fitPrecision_8 .. L.fitPrecision_16
    refine ⟨_, _, Nat.le_refl _, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, one, Precision.width, BitVec.toNat_udiv]
  | double =>
    rw [ite_eq_left (by simp [compared_eq, code, widthCode])]
    refine ⟨_, _, by omega, rfl, Frame.refl.cmp, ?_⟩
    simp [get_compared, Precision.width]

private theorem fit (code : s.get .X15 = widthCode prec) (one : s.get .X0 = 1)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+9) pc%L.fitPrecision s = exec g (CPU.returnPC s .X30) t ∧
      Frame s t [.X17, .X20, .X0] ∧ (t.get .X17).toNat =
        (s.get .X17).toNat / 2^(64-prec.width) * 256 := by
  obtain ⟨g, t, enough, run, fr, mag⟩ := discard code one (gas+4)
  obtain ⟨k, rfl⟩ := splitGas g 4
  rw [run]
  scan_pc L.discardLow .. L.normalDone
  let u := ((t.put .X0 256).put .X17 (t.get .X17 / 256)).put .X17 ((t.get .X17 / 256) * 256)
  have fu : Frame s u [.X17, .X20, .X0] :=
    (((fr.weaken (by decide)).put (by decide)).put (by decide)).put (by decide)
  refine ⟨k, u, by omega, ?_, fu, ?_⟩
  · rw [← fu.ret]
    simp [u, get_put]
  · have := (s.get .X17).isLt
    simp only [u, get_put, ite_true, BitVec.toNat_mul, BitVec.toNat_udiv, mag,
      Nat.div_div_eq_div_mul]
    cases prec <;> simp [Precision.width] <;> omega

private theorem high_result (code : s.get .X15 = widthCode prec) (one : s.get .X0 = 1)
    (limit : s.get .X22 = half) (hi : s.get .X21 ≠ 0) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+581) pc%L.normalise_20 s = exec g (CPU.returnPC s .X30) t ∧
      Frame s t mathRegs ∧ Number prec (fromNat prec (limbs s)) t := by
  obtain ⟨g, t, enough, run, fr, high, exp⟩ := pair_path limit hi (gas+9)
  obtain ⟨k, rfl⟩ := splitGas g 9
  obtain ⟨l, u, spare, go, fu, mag⟩ := fit ((fr.reg _ (by decide)).trans code)
    ((fr.reg _ (by decide)).trans one) k
  have work : Frame s u mathRegs := (fr.weaken (by decide)).trans (fu.weaken (by decide))
  have nz : limbs s ≠ 0 := by
    rw [Ne, ← BitVec.toNat_inj] at hi
    change (s.get .X21).toNat ≠ 0 at hi
    unfold limbs; omega
  rw [fr.ret] at go
  rw [fromNat_spec prec nz (limbs_bound s) (by cases prec <;> decide)]
  rw [high, divide64] at mag
  refine ⟨l, u, by omega, run.trans go, work, (work.reg _ (by decide)).trans code, ?_, mag⟩
  rw [fu.reg _ (by decide), exp, BitVec.ofInt_natCast]

theorem low_result (code : s.get .X15 = widthCode prec) (one : s.get .X0 = 1)
    (limit : s.get .X22 = half) (nz : (s.get .X17).toNat ≠ 0) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+334) pc%L.lowLimb_12 s = exec g (CPU.returnPC s .X30) t ∧
      Frame s t mathRegs ∧ Number prec (fromNat prec (s.get .X17).toNat) t := by
  obtain ⟨g, t, enough, run, fr, high, exp⟩ := low_path limit one nz (gas+9)
  obtain ⟨k, rfl⟩ := splitGas g 9
  obtain ⟨l, u, spare, go, fu, mag⟩ := fit ((fr.reg _ (by decide)).trans code)
    ((fr.reg _ (by decide)).trans one) k
  have work : Frame s u mathRegs := (fr.weaken (by decide)).trans (fu.weaken (by decide))
  rw [fr.ret] at go
  rw [fromNat_spec prec nz (s.get .X17).isLt (by cases prec <;> decide)]
  rw [high] at mag
  refine ⟨l, u, by omega, run.trans go, work, (work.reg _ (by decide)).trans code, ?_, mag⟩
  rw [fu.reg _ (by decide), exp, BitVec.ofInt_natCast]

private theorem low_limb (code : s.get .X15 = widthCode prec) (one : s.get .X0 = 1)
    (limit : s.get .X22 = half) (hi : s.get .X21 = 0) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+581) pc%L.lowLimb s = exec g (CPU.returnPC s .X30) t ∧
      Frame s t mathRegs ∧ Number prec (fromNat prec (limbs s)) t := by
  scan_pc L.lowLimb .. L.lowLimb_8
  let t := compared (s.put .X14 0) .X17 0
  have fr : Frame s t [.X14] := (Frame.refl.put (by decide)).cmp
  have nv : limbs s = (s.get .X17).toNat := by simp [limbs, hi]
  rw [nv]
  by_cases zero : s.get .X17 = 0#64
  · rw [ite_eq_left (by simp [compared_eq, get_put, zero]), more (step%L.normalDone _)]
    refine ⟨gas+577, t, by omega, ?_, fr.weaken (by decide),
      (fr.reg _ (by decide)).trans code, ?_, ?_⟩
    · rw [← fr.ret]
    · simp [t, zero, fromNat, get_put, get_compared]
    · simp [t, zero, fromNat, get_put, get_compared]
  · have nz : (t.get .X17).toNat ≠ 0 := by
      rw [fr.reg _ (by decide)]
      exact fun h => zero (BitVec.toNat_inj.mp h)
    rw [ite_eq_right (by simp [compared_eq, get_put, zero])]
    obtain ⟨g, u, enough, run, fu, next⟩ := low_result
      ((fr.reg _ (by decide)).trans code) ((fr.reg _ (by decide)).trans one)
      ((fr.reg _ (by decide)).trans limit) nz (gas+244)
    rw [fr.ret] at run
    rw [fr.reg _ (by decide)] at next
    exact ⟨g, u, by omega, run, (fr.weaken (by decide)).trans fu, next⟩

theorem init (s : CPU.State) (gas : Nat) :
    ∃ t, Frame s t [.X0, .X22] ∧ t.get .X0 = 1 ∧ t.get .X22 = half ∧
      exec (gas+5) pc%L.normalise s = exec gas (if t.get .X21 = 0 then pc%L.lowLimb else pc%L.normalise_20) t := by
  scan_pc L.normalise .. L.normalise_16
  let t := compared (((s.put .X0 1).put .X22 0).put .X22 half) .X21 0
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · exact (((Frame.refl.put (by decide)).put (by decide)).put (by decide)).cmp
  all_goals simp [t, get_put, get_compared, compared_eq, half]

theorem normalize (code : s.get .X15 = widthCode prec) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t mathRegs ∧
      Number prec (fromNat prec (limbs s)) t ∧
      exec (gas+586) pc%L.normalise s = exec g (CPU.returnPC s .X30) t := by
  obtain ⟨a, fa, one, limit, run⟩ := init s (gas+581)
  have same : limbs a = limbs s := by
    rw [limbs, fa.reg _ (by decide), fa.reg _ (by decide)]; rfl
  have fmt := (fa.reg _ (by decide)).trans code
  rw [run, ← same, ← fa.ret]
  split
  · rename_i hi
    obtain ⟨g, t, enough, go, ft, regs⟩ := low_limb fmt one limit hi gas
    exact ⟨g, t, enough, (fa.weaken (by decide)).trans ft, regs, go⟩
  · rename_i hi
    obtain ⟨g, t, enough, go, ft, regs⟩ := high_result fmt one limit hi gas
    exact ⟨g, t, enough, (fa.weaken (by decide)).trans ft, regs, go⟩

end Normalize
end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
