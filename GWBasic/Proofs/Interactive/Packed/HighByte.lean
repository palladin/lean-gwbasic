import GWBasic.Proofs.Interactive.Packed.ReadMantissa

/-! Restore the implicit leading bit. On disk its place holds the
sign, so the positive and negative paths differ by 128. -/

namespace GWBasic.Proofs.Interactive.Entry

numeric_images
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value)
open Spec.MBF (Precision Magnitude unpack sign)

verify_pc L.readPacked_28 .. L.positiveMBF

variable {s t : CPU.State} {i k gas reserve n : Nat} {v : Value} {p : Precision}
abbrev highRegs : List XReg := [.X17, .X20, .X23, .X27]

def leading (b : UInt8) := b.toNat % 128 + 128

private theorem restore {b : UInt8} (val : s.get .X17 = CPU.widen b) (zero : s.get .X23 = 0)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+4) pc%L.readPacked_52 s = segment g pc%L.readMantissa t ∧
      Frame s t [.X17,.X23] ∧ t.get .X17 = .ofNat 64 (leading b) ∧
      t.get .X23 = signWord (decide (128 ≤ b.toNat)) := by
  let a := compared s .X17 128
  have cmp : a.ge = true ↔ 128 ≤ b.toNat := by
    change decide (128#64 ≤ s.get .X17) = true ↔ _
    rw [decide_eq_true_eq, val, BitVec.le_def, Reader.wide]; rfl
  have bound := b.toNat_lt
  rw [internal (step%L.readPacked_52 _), internal (step%L.readPacked_56 _)]
  by_cases neg : 128 ≤ b.toNat
  · rw [cmp.mpr neg, ite_eq_right (by decide)]
    scan_segment L.readPacked_60 .. L.readPacked_64
    refine ⟨_, _, Nat.le_refl _, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · have eq : leading b = b.toNat := by unfold leading; omega
      rw [get_put, ite_eq_right (by decide), get_compared, val, eq, widen_nat]
    · simp [get_put, signWord, neg]
  · have clear := Bool.eq_false_iff.mpr (mt cmp.mp neg)
    rw [clear, ite_eq_left (by decide), internal (step%L.positiveMBF _)]
    refine ⟨gas+1, _, by omega, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · have eq : leading b = b.toNat + 128 := by unfold leading; omega
      rw [get_put, ite_eq_left rfl, get_compared, val, widen_nat, eq, BitVec.ofNat_add]; rfl
    · simp [get_put, get_compared, signWord, neg, zero]

theorem highByte {b : UInt8} (fits : i+k < 65536)
    (pos : s.get .X20 = .ofNat 64 (i+(k+1))) (zero : s.get .X23 = 0)
    (byte : s.read (.ofNat 64 (i+k)) = b) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+7) pc%L.readPacked_40 s = segment g pc%L.readMantissa t ∧ Frame s t highRegs ∧
      t.get .X20 = .ofNat 64 (i+k) ∧ t.get .X17 = .ofNat 64 (leading b) ∧
      t.get .X23 = signWord (decide (128 ≤ b.toNat)) := by
  have move : s.get .X20 - 1 = .ofNat 64 (i+k) := by rw [pos, ← Nat.add_assoc, previous]
  have pre : ∃ a : CPU.State, segment (gas+7) pc%L.readPacked_40 s = segment (gas+4) pc%L.readPacked_52 a ∧
      Frame s a [.X20,.X17,.X27] ∧ a.get .X20 = .ofNat 64 (i+k) ∧ a.get .X17 = CPU.widen b := by
    scan_segment L.readPacked_40 .. L.readPacked_48
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put]; exact move
    · simp [get_put, read_put]
      rw [show s.get .X20 - 1#64 = _ from move, small_mask fits, byte]
  obtain ⟨a, read, fr, idx, val⟩ := pre
  obtain ⟨g, t, lo, run, keep, acc, neg⟩ := restore val ((fr.reg _ (by decide)).trans zero) gas
  exact ⟨g, t, lo, read.trans run, (fr.weaken (by decide)).trans (keep.weaken (by decide)),
    (keep.reg _ (by decide)).trans idx, acc, neg⟩

def significant (p : Precision) (bits : Nat) :=
  2^(p.width-1) + bits % 2^(p.width-1)

theorem lowCount_spec (p : Precision) :
    256^(lowCount p + 1) = 2^p.width ∧ 128 * 256^lowCount p = 2^(p.width-1) := by
  cases p <;> decide

theorem leading_spec (p : Precision) (bits : Nat) :
    leading (bits / 256^lowCount p).toUInt8 = significant p bits / 256^lowCount p ∧
    decide (128 ≤ (bits / 256^lowCount p).toUInt8.toNat) = bits.testBit (p.width-1) ∧
    littleEndian bits (lowCount p) = littleEndian (significant p bits) (lowCount p) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  refine ⟨?_, ?_, low_bytes _ ?_⟩
  · change (bits / 256^lowCount p % 256) % 128 + 128 = _
    cases p <;> simp [significant, lowCount, Precision.width] <;> omega
  · rw [decide_eq_decide]
    cases p <;> simp [lowCount, Precision.width] <;> omega
  · cases p <;> simp [significant, lowCount, Precision.width] <;> omega

end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
