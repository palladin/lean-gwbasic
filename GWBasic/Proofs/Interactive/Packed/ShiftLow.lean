import GWBasic.Proofs.Interactive.Packed.ShiftPair

/-! Small coefficients use only X17. If the upper half is empty
the first 32 shifts are combined into a single instruction. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
variable {s t : CPU.State} {prec : Precision} {x : Magnitude}

open Spec.MBF (fromNat)

namespace Normalize

def lowRegs : List XReg := [.X14, .X17, .X20]

private theorem low_step (limit : s.get .X22 = half) (small : (s.get .X17).toNat < 2^63)
    (gas : Nat) :
    ∃ t, exec (gas+5) pc%L.shiftMagnitude s = exec gas pc%L.shiftMagnitude t ∧ Frame s t lowRegs ∧
      (t.get .X17).toNat = (s.get .X17).toNat + (s.get .X17).toNat ∧
      t.get .X14 = s.get .X14 - 1 := by
  scan_pc L.shiftMagnitude .. L.shiftMagnitude_4
  have off : ¬half ≤ s.get .X17 := mt (word_half _).mp (Nat.not_le.mpr small)
  rw [ite_eq_right (by simp [compared_ge, limit, off])]
  scan_pc L.shiftMagnitude_8 .. L.shiftMagnitude_16
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · keep_registers
  · simp [get_put, get_compared, BitVec.toNat_add]
    omega
  · simp [get_put, get_compared]

private theorem low_loop {k e : Nat} (limit : s.get .X22 = half)
    (exp : s.get .X14 = .ofNat 64 (e+k))
    (top : Top ((s.get .X17).toNat * 2^k) 64) (gas : Nat) :
    ∃ t, exec (gas+2+5*k) pc%L.shiftMagnitude s = exec gas pc%L.fitPrecision t ∧ Frame s t lowRegs ∧
      (t.get .X17).toNat = (s.get .X17).toNat * 2^k ∧ t.get .X14 = .ofNat 64 e := by
  induction k generalizing s with
  | zero =>
    have large : half ≤ s.get .X17 := (word_half _).mpr (by simpa using top.1)
    rw [Nat.mul_zero, Nat.add_zero]
    scan_pc L.shiftMagnitude .. L.shiftMagnitude_4
    rw [ite_eq_left (by simp [compared_ge, limit, large])]
    refine ⟨_, rfl, Frame.refl.cmp, ?_, exp⟩
    simp [get_compared]
  | succ k ih =>
    have small : (s.get .X17).toNat < 2^63 := by have := below top; omega
    obtain ⟨t, run, fr, sum, next⟩ := low_step limit small (gas+2+5*k)
    have mag : (t.get .X17).toNat * 2^k = (s.get .X17).toNat * 2^(k+1) := by
      rw [sum, shift_double]
    rw [exp, ← Nat.add_assoc, ofNat_succ] at next
    obtain ⟨u, go, fu, value, last⟩ :=
      ih ((fr.reg _ (by decide)).trans limit) next (by rw [mag]; exact top)
    rw [mag] at value
    rw [Nat.mul_succ, ← Nat.add_assoc (gas+2), run, go]
    exact ⟨u, rfl, fr.trans fu, value, last⟩

private theorem low_entry (one : s.get .X0 = 1) (gas : Nat) :
    let n := (s.get .X17).toNat
    let bits := if n < 2^32 then 32 else 0
    ∃ g t, gas ≤ g ∧ exec (gas+8) pc%L.lowLimb_12 s = exec g pc%L.shiftMagnitude t ∧ Frame s t lowRegs ∧
      (t.get .X17).toNat = n*2^bits ∧ t.get .X14 = .ofNat 64 (192-bits) := by
  dsimp only
  scan_pc L.lowLimb_12 .. L.lowLimb_28
  have cmp : (4294967296 : Word) ≤ s.get .X17 ↔ ¬ (s.get .X17).toNat < 2^32 := by
    rw [BitVec.le_def, Nat.not_lt]; rfl
  by_cases small : (s.get .X17).toNat < 2^32
  · have off : ¬4294967296#64 ≤ s.get .X17 := fun h => cmp.mp h small
    rw [ite_eq_right (by simp [compared_ge, get_put, one, off]), ite_eq_left small]
    scan_pc L.lowLimb_32 .. L.lowLimb_40
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    · simp [get_put, get_compared]
  · have on' : 4294967296#64 ≤ s.get .X17 := cmp.mpr small
    rw [ite_eq_left (by simp [compared_ge, get_put, one, on']), ite_eq_right small]
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [get_put, get_compared]

theorem low_path (limit : s.get .X22 = half) (one : s.get .X0 = 1)
    (nz : (s.get .X17).toNat ≠ 0) (gas : Nat) :
    let n := (s.get .X17).toNat
    ∃ g t, gas ≤ g ∧ exec (gas+325) pc%L.lowLimb_12 s = exec g pc%L.fitPrecision t ∧ Frame s t lowRegs ∧
      (t.get .X17).toNat = aligned n 64 ∧ t.get .X14 = .ofNat 64 (exponent n) := by
  let n := (s.get .X17).toNat
  let bits := if n < 2^32 then 32 else 0
  let k := count n 64 - bits
  have fits : n < 2^64 := (s.get .X17).isLt
  have len := size (n := n) nz fits
  have le : bits ≤ count n 64 := by
    unfold bits count
    split
    · rename_i small
      have := (Nat.log2_lt nz).mpr small
      unfold n; omega
    · exact Nat.zero_le _
  have bound : k ≤ 63 := by unfold k count; omega
  have id : bits + k = count n 64 := Nat.add_sub_of_le le
  obtain ⟨g, t, enough, run, fr, value, exp⟩ := low_entry one (gas+317)
  have old : (t.get .X17).toNat = n*2^bits := value
  have mag : (t.get .X17).toNat * 2^k = aligned n 64 := by
    rw [old, Nat.mul_assoc, ← Nat.pow_add, id]; rfl
  have expo : t.get .X14 = .ofNat 64 (exponent n+k) := by
    rw [exp]
    change BitVec.ofNat 64 (192-bits) = _
    have : 192-bits = exponent n + k := by
      unfold count at id
      unfold exponent
      omega
    rw [this]
  obtain ⟨l, rfl⟩ : ∃ l, g = l+2+5*k := ⟨g-2-5*k, by omega⟩
  obtain ⟨u, go, fu, result, last⟩ :=
    low_loop ((fr.reg _ (by decide)).trans limit) expo (by rw [mag]; exact top nz fits) l
  exact ⟨l, u, by omega, run.trans go, fr.trans fu, result.trans mag, last⟩

end Normalize
end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
