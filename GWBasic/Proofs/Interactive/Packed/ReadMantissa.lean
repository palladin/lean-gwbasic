import GWBasic.Proofs.Interactive.Packed.ReadInteger

/-! Read the low bytes from high to low. At each step X17 already
contains the part above the remaining bytes. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value)
open Spec.MBF (Precision Magnitude unpack sign)

verify_pc L.readMantissa .. L.nextMantissaByte_32

variable {s t : CPU.State} {i k gas reserve n : Nat} {v : Value} {p : Precision}
theorem shiftByte (n : Nat) :
    BitVec.ofNat 64 n <<< 8 = BitVec.ofNat 64 (n*256) := by
  rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  change n % 2^64 * 256 % 2^64 = n * 256 % 2^64
  rw [Nat.mod_mul_mod]

theorem prependByte (n k : Nat) :
    CPU.widen (n/256^k).toUInt8 + (BitVec.ofNat 64 (n/256^(k+1)) <<< 8) =
      .ofNat 64 (n/256^k) := by
  rw [widen_nat, shiftByte, ← BitVec.ofNat_add, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  exact congrArg (BitVec.ofNat 64) (Nat.mod_add_div' _ _)

abbrev readLowRegs : List XReg := [.X17,.X20,.X22,.X27]

private theorem readLow (fits : i+k < 65536) (pos : s.get .X20 = .ofNat 64 (i+(k+1)))
    (val : s.get .X17 = .ofNat 64 (n/256^(k+1)))
    (byte : s.read (.ofNat 64 (i+k)) = (n/256^k).toUInt8) (gas : Nat) :
    ∃ t, segment (gas+4) pc%L.nextMantissaByte s = segment gas pc%L.nextMantissaByte_16 t ∧ Frame s t readLowRegs ∧
      t.get .X20 = .ofNat 64 (i+k) ∧ t.get .X17 = .ofNat 64 (n/256^k) := by
  have move : s.get .X20 - 1 = .ofNat 64 (i+k) := by rw [pos, ← Nat.add_assoc, previous]
  scan_segment L.nextMantissaByte .. L.nextMantissaByte_12
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · keep_registers
  · simp only [get_put, ite_true, show XReg.X17 ≠ .X20 by decide, show XReg.X22 ≠ .X20 by decide,
      show XReg.X27 ≠ .X20 by decide, ite_false, move]
  · simp only [get_put, read_put, move, small_mask fits, byte, val, ite_true, ite_false,
      show XReg.X20 ≠ .X17 by decide, show XReg.X22 ≠ .X17 by decide,
      show XReg.X27 ≠ .X17 by decide, prependByte]

theorem mantissa (fits : i+k < 65536) (pos : s.get .X20 = .ofNat 64 (i+(k+1)))
    (first : s.get .X21 = .ofNat 64 i) (val : s.get .X17 = .ofNat 64 (n/256^(k+1)))
    (buf : bytesAt s i (littleEndian n (k+1))) (gas : Nat) :
    ∃ t, segment (gas+6*(k+1)) pc%L.nextMantissaByte s = segment gas pc%L.nextMantissaByte_24 t ∧
      Frame s t readLowRegs ∧ t.get .X17 = .ofNat 64 n := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [endian_last, bytesAt.append] at buf
    obtain ⟨bs, last⟩ := buf
    rw [show (littleEndian n _).length = _ from List.length_map _] at last
    rw [List.length_range] at last
    rw [Nat.mul_succ, ← Nat.add_assoc]
    obtain ⟨a, pre, fr, idx, acc⟩ := readLow fits pos val (bytesAt.cons.mp last).1 (gas+6*k+2)
    let b := compared a .X20 (a.get .X21)
    have keep : Frame s b readLowRegs := fr.cmp
    have low := (fr.reg .X21 (by decide)).trans first
    have go : segment (gas+6*k+6) pc%L.nextMantissaByte s = _ := pre
    rw [go, internal (step%L.nextMantissaByte_16 _), BitVec.shiftLeft_zero, internal (step%L.nextMantissaByte_20 _), compared_eq, idx]
    have check : (BitVec.ofNat 64 (i+k) == a.get .X21) = true ↔ k = 0 := by
      rw [low, beq_iff_eq, Store.ofNat_eq (by omega) (by omega)]; omega
    cases k with
    | zero =>
      rw [check.mpr rfl, ite_eq_right (by decide)]
      rw [Nat.pow_zero, Nat.div_one] at acc
      exact ⟨b, rfl, keep, acc⟩
    | succ k =>
      rw [ite_eq_left (by simp [← Bool.not_eq_true, check])]
      obtain ⟨t, run, ft, done⟩ := ih k (by omega) (s := b) (by omega) idx low acc (bs.same keep.mem)
      exact ⟨t, run, keep.trans ft, done⟩

end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
