import GWBasic.Proofs.Interactive.Packed.Scalar

/-! The integer reader takes a two's-complement word and leaves its
absolute value in X17 and its sign in X23. -/

namespace GWBasic.Proofs.Interactive.Entry

numeric_images
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value)
open Spec.MBF (Precision Magnitude unpack sign)

verify_pc L.readInt16 .. L.packedDone

variable {s t : CPU.State} {i k gas reserve n : Nat} {v : Value} {p : Precision}
theorem previous (i : Nat) : BitVec.ofNat 64 (i+1) - 1 = .ofNat 64 i := by
  rw [BitVec.ofNat_add i 1]
  exact BitVec.add_sub_cancel _ _

private theorem combine (fits : i+1 < 65536) (bound : n ≤ 65535)
    (pos : s.get .X20 = .ofNat 64 (i+1)) (lo : s.read (.ofNat 64 i) = n.toUInt8)
    (hi : s.get .X14 = CPU.widen (n >>> 8).toUInt8) (gas : Nat) :
    ∃ t, segment (gas+4) pc%L.readInt16 s = segment gas pc%L.readInt16_16 t ∧ Frame s t decodeRegs ∧
      t.get .X17 = .ofNat 64 n ∧ t.get .X23 = s.get .X23 := by
  scan_segment L.readInt16 .. L.readInt16_12
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · keep_registers
  · simp only [get_put, read_put, pos, previous, small_mask (by omega : i < 65536), lo, hi,
      ite_true, show XReg.X20 ≠ .X14 by decide, show XReg.X27 ≠ .X14 by decide,
      show XReg.X17 ≠ .X14 by decide, ite_false, Store.header bound]
  · simp [get_put]

private theorem magnitude {n : Int16} (gas : Nat) (zero : s.get .X23 = 0)
    (val : s.get .X17 = .ofNat 64 n.toUInt16.toNat) :
    ∃ g t, gas ≤ g ∧ segment (gas+8) pc%L.readInt16_16 s = segment g (CPU.returnPC s .X30) t ∧
      Frame s t decodeRegs ∧ t.get .X23 = signWord (Value.integer n).negative ∧
      (t.get .X17).toNat = n.toInt.natAbs := by
  let a := s.put .X0 32768
  let b := compared a .X17 (a.get .X0)
  have init : Frame s b decodeRegs := by unfold b a; keep_registers
  have bound := n.toUInt16.toNat_lt
  have test : b.ge = true ↔ 32768 ≤ n.toUInt16.toNat := by
    change decide (a.get .X0 ≤ a.get .X17) = true ↔ _
    have eq : a.get .X0 = .ofNat 64 32768 := by unfold a; rw [get_put, ite_eq_left rfl]; rfl
    have load : a.get .X17 = .ofNat 64 n.toUInt16.toNat := by simp [a, get_put, val]
    rw [decide_eq_true_eq, eq, load, Store.ofNat_ge (by decide) (by omega)]
  have step : segment (gas+8) pc%L.readInt16_16 s = segment (gas+5) (if !b.ge then pc%L.packedDone else pc%L.readInt16_28) b := by
    scan_segment L.readInt16_16 .. L.readInt16_24
    rw [BitVec.shiftLeft_zero]
  have link : CPU.returnPC b .X30 = CPU.returnPC s .X30 := by rw [CPU.returnPC, init.reg _ (by decide)]; rfl
  have word : b.get .X17 = .ofNat 64 n.toUInt16.toNat := by simp [b, a, get_compared, get_put, val]
  rw [step]
  by_cases small : n.toUInt16.toNat < 32768
  · have clear : b.ge = false := Bool.eq_false_iff.mpr (mt test.mp (by omega))
    rw [clear, ite_eq_left (by decide), internal (step%L.packedDone _), link]
    refine ⟨gas+4, b, by omega, rfl, init, ?_, ?_⟩
    · have nonneg : 0 ≤ n.toInt := by rw [int16, ite_eq_left small]; omega
      simp [signWord, Value.negative, Int16.lt_iff_toInt_lt, Int.not_lt.mpr nonneg, b, a,
        get_compared, get_put, zero]
    · rw [word, BitVec.toNat_ofNat, unsigned16 _ small]; omega
  · have set := test.mpr (by omega)
    rw [set, ite_eq_right (by decide)]
    scan_segment L.readInt16_28 .. L.packedDone
    have neg : n.toInt < 0 := by rw [int16, ite_eq_right small]; omega
    let t := (((b.put .X23 1).put .X0 65535).put .X17 (65535 - b.get .X17)).put .X17
      (65535 - b.get .X17 + 1)
    refine ⟨gas, t, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
    all_goals unfold t
    · simp [CPU.returnPC, get_put, init.reg .X30 (by decide)]
    · exact (((init.put (by decide)).put (by decide)).put (by decide)).put (by decide)
    · simp [get_put, signWord, Value.negative, Int16.lt_iff_toInt_lt, neg]
    · simp only [get_put, ite_true, show XReg.X0 ≠ .X17 by decide, show XReg.X23 ≠ .X17 by decide,
        ite_false, word, BitVec.toNat_add, BitVec.toNat_sub,
        BitVec.toNat_ofNat, int16, ite_eq_right small]
      change ((2^64 - (n.toUInt16.toNat % 2^64) + 65535) % 2^64 + 1) % 2^64 = _
      omega

theorem readInteger (n : Int16) (gas : Nat) (fits : i+2 ≤ 65536) (len : s.get .X15 = 2)
    (pos : s.get .X19 = .ofNat 64 i) (buf : bytesAt s i (valueBytes (.integer n))) :
    ∃ g t, gas ≤ g ∧ segment (gas+19) pc%L.readPacked s = segment g (CPU.returnPC s .X30) t ∧
      Frame s t loadRegs ∧ t.get .X19 = .ofNat 64 (i+2) ∧ Holds t (.integer n) := by
  change bytesAt s i [n.toUInt16.toNat.toUInt8, (n.toUInt16.toNat >>> 8).toUInt8] at buf
  obtain ⟨lo, rest⟩ := bytesAt.cons.mp buf
  have high := (bytesAt.cons.mp rest).1
  obtain ⟨a, pre, fr, sign, off, prev, hi⟩ := readStart (k := 1) len pos (by omega) high (gas+12)
  have low : a.read (.ofNat 64 i) = n.toUInt16.toNat.toUInt8 := by rw [CPU.State.read, fr.mem]; exact lo
  obtain ⟨b, go, keep, num, zero⟩ := combine (n := n.toUInt16.toNat) (by omega : i+1 < 65536)
    (by have := n.toUInt16.toNat_lt; omega) prev low hi (gas+8)
  obtain ⟨g, t, left, run, saved, neg, val⟩ := magnitude (n := n) gas (zero.trans sign) num
  have frame := fr.trans ((keep.trans saved).weaken (by decide))
  have link : CPU.returnPC b .X30 = CPU.returnPC s .X30 := by
    rw [CPU.returnPC, (fr.trans (keep.weaken (by decide))).reg _ (by decide)]; rfl
  have pos' : t.get .X19 = .ofNat 64 (i+2) := by
    exact ((saved.reg _ (by decide)).trans ((keep.reg _ (by decide)).trans off))
  rw [link] at run
  exact ⟨g, t, left, pre.trans (go.trans run), frame, pos', neg, (frame.reg _ (by decide)).trans len, val⟩

end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
