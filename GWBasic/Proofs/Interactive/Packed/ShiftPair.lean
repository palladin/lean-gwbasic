import GWBasic.Proofs.Interactive.Packed.Alignment
import GWBasic.Proofs.Interactive.Packed.Code

/-! Shift the two limbs together until the top bit is set.
The carry into the upper limb is the old high bit of X17. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
variable {s t : CPU.State} {prec : Precision} {x : Magnitude}

open Spec.MBF (fromNat)

namespace Normalize

def limbs (s : CPU.State) := (s.get .X21).toNat * 2^64 + (s.get .X17).toNat
def shiftRegs : List XReg := [.X14, .X17, .X21]
def half : Word := 9223372036854775808

theorem limbs_bound (s : CPU.State) : limbs s < 2^128 := by
  have := (s.get .X21).isLt
  have := (s.get .X17).isLt
  unfold limbs; omega

theorem limbs_high (s : CPU.State) : limbs s / 2^64 = (s.get .X21).toNat := by
  have := (s.get .X17).isLt
  unfold limbs; omega

theorem word_half (x : Word) : half ≤ x ↔ 2^63 ≤ x.toNat := by
  rw [BitVec.le_def]; rfl

theorem pair_half (s : CPU.State) : half ≤ s.get .X21 ↔ 2^127 ≤ limbs s := by
  rw [word_half, ← limbs_high]; omega

private theorem high_carry (limit : s.get .X22 = half)
    (small : limbs s < 2^127) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.shiftPair_8 s = exec g pc%L.noCarry t ∧ Frame s t [.X21] ∧
      (t.get .X21).toNat = (s.get .X21).toNat * 2 + (s.get .X17).toNat / 2^63 := by
  have low := (s.get .X17).isLt
  unfold limbs at small
  scan_pc L.shiftPair_8 .. L.shiftPair_16
  simp only [compared_ge, get_put, reduceCtorEq, ite_false, limit, BitVec.shiftLeft_zero,
    Bool.not_eq_true', decide_eq_false_iff_not, word_half]
  split
  · refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, BitVec.toNat_add]
      omega
  · rw [more (step%L.shiftPair_20 _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, BitVec.toNat_add]
      omega

private theorem pair_step (limit : s.get .X22 = half) (small : limbs s < 2^127) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+9) pc%L.shiftPair s = exec g pc%L.shiftPair t ∧ Frame s t shiftRegs ∧
      limbs t = limbs s + limbs s ∧ t.get .X14 = s.get .X14 - 1 := by
  scan_pc L.shiftPair .. L.shiftPair_4
  rw [ite_eq_right (by simp [compared_ge, limit, pair_half, Nat.not_le.mpr small])]
  let a := compared s .X21 (s.get .X22 <<< (0 : Nat))
  obtain ⟨g, t, enough, run, fr, hi⟩ := high_carry (s := a) limit small (gas+3)
  obtain ⟨k, rfl⟩ := splitGas g 3
  rw [run]
  scan_pc L.noCarry .. L.noCarry_8
  have prior : Frame s t [.X21] := Frame.refl.cmp.trans fr
  refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
  · exact ((prior.weaken (by decide)).put (by decide)).put (by decide)
  · have := (s.get .X17).isLt
    simp only [limbs, get_put, ite_true, reduceCtorEq, ite_false, BitVec.shiftLeft_zero,
      BitVec.toNat_add, hi, prior.reg .X17 (by decide), a, get_compared]
    omega
  · simp [get_put, prior.reg .X14 (by decide)]

theorem pair_loop {k e : Nat} (limit : s.get .X22 = half)
    (exp : s.get .X14 = .ofNat 64 (e+k))
    (top : Top (limbs s * 2^k) 128) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4+9*k) pc%L.shiftPair s = exec g pc%L.fitPrecision t ∧ Frame s t shiftRegs ∧
      (t.get .X17).toNat = limbs s * 2^k / 2^64 ∧ t.get .X14 = .ofNat 64 e := by
  induction k generalizing s gas with
  | zero =>
    have large : 2^127 ≤ limbs s := by simpa [Top] using top.1
    rw [Nat.mul_zero, Nat.add_zero]
    scan_pc L.shiftPair .. L.shiftPair_4
    rw [ite_eq_left (by simp [compared_ge, limit, pair_half, large])]
    scan_pc L.pairReady .. L.pairReady_4
    refine ⟨_, _, Nat.le_refl _, rfl, Frame.refl.cmp.put (by decide), ?_, ?_⟩
    · simp [get_put, get_compared]
      exact (limbs_high s).symm
    · simp [get_put, get_compared, exp]
  | succ k ih =>
    have small : limbs s < 2^127 := by have := below top; omega
    obtain ⟨g, t, enough, run, fr, sum, next⟩ := pair_step limit small (gas+4+9*k)
    obtain ⟨a, rfl⟩ : ∃ a, g = a+4+9*k := ⟨g-4-9*k, by omega⟩
    have mag : limbs t * 2^k = limbs s * 2^(k+1) := by rw [sum, shift_double]
    rw [exp, ← Nat.add_assoc, ofNat_succ] at next
    obtain ⟨l, u, spare, go, fu, value, last⟩ :=
      ih ((fr.reg _ (by decide)).trans limit) next (by rw [mag]; exact top) a
    rw [mag] at value
    rw [Nat.mul_succ, ← Nat.add_assoc (gas+4), run, go]
    exact ⟨l, u, by omega, rfl, fr.trans fu, value, last⟩

theorem pair_path (limit : s.get .X22 = half) (hi : s.get .X21 ≠ 0) (gas : Nat) :
    let n := limbs s
    ∃ g t, gas ≤ g ∧ exec (gas+572) pc%L.normalise_20 s = exec g pc%L.fitPrecision t ∧ Frame s t shiftRegs ∧
      (t.get .X17).toNat = aligned n 128 / 2^64 ∧ t.get .X14 = .ofNat 64 (exponent n) := by
  have large : 2^64 ≤ limbs s := by
    rw [Ne, ← BitVec.toNat_inj] at hi
    change (s.get .X21).toNat ≠ 0 at hi
    unfold limbs; omega
  have nz : limbs s ≠ 0 := by omega
  have lower := (Nat.le_log2 nz).mpr large
  have upper := size nz (limbs_bound s)
  have shifts : count (limbs s) 128 ≤ 63 := by unfold count; omega
  let t := s.put .X14 256
  have fr : Frame s t shiftRegs := Frame.refl.put (by decide)
  have same : limbs t = limbs s := by simp [limbs, t, get_put]
  have exp : t.get .X14 = .ofNat 64 (exponent (limbs s) + count (limbs s) 128) := by
    rw [show exponent (limbs s) + count (limbs s) 128 = 256 by unfold exponent count; omega]
    simp [t, get_put]
  have len : Top (limbs t * 2^count (limbs s) 128) 128 := by
    rw [same]; exact top nz (limbs_bound s)
  obtain ⟨g, u, enough, run, fu, mag, last⟩ := pair_loop ((fr.reg _ (by decide)).trans limit)
    exp len (gas+567-9*count (limbs s) 128)
  rw [same] at mag
  rw [more (step%L.normalise_20 _), show gas+571 = gas+567-9*count (limbs s) 128+4+9*count (limbs s) 128 by omega]
  exact ⟨g, u, by omega, run, fr.trans fu, mag, last⟩

end Normalize
end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
