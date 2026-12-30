import GWBasic.Proofs.Interactive.Packed.HighByte

/-! The leading byte determines the sign and the top seven fraction
bits. A zero exponent bypasses the rest of the payload entirely. -/

namespace GWBasic.Proofs.Interactive.Entry

numeric_images
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value)
open Spec.MBF (Precision Magnitude unpack sign)

variable {s t : CPU.State} {i k gas reserve n : Nat} {v : Value} {p : Precision}
abbrev fractionRegs : List XReg := [.X0,.X17,.X20,.X21,.X22,.X27]

private theorem fraction (pos : s.get .X20 = .ofNat 64 (i+k))
    (endPtr : s.get .X19 = .ofNat 64 (i+(k+2))) (width : s.get .X15 = .ofNat 64 (k+2))
    (fits : i+k < 65536) (nz : 0 < k) (val : s.get .X17 = .ofNat 64 (n / 256^k))
    (buf : bytesAt s i (littleEndian n k)) (gas : Nat) :
    ∃ t, segment (gas+3+6*k+1) pc%L.readMantissa s = segment gas (CPU.returnPC s .X30) t ∧
      Frame s t fractionRegs ∧ t.get .X17 = .ofNat 64 (n*256) := by
  cases k with
  | zero => contradiction
  | succ k =>
    let a := s.put .X21 (s.get .X19 - s.get .X15)
    have fr : Frame s a [.X21] := Frame.refl.put (by decide)
    have idx : a.get .X21 = .ofNat 64 i := by
      unfold a
      rw [get_put, ite_eq_left rfl, endPtr, width, BitVec.ofNat_add i (k+1+2)]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨b, run, keep, acc⟩ := mantissa (by omega : i+k < 65536)
      ((fr.reg _ (by decide)).trans pos) idx ((fr.reg _ (by decide)).trans val) (buf.same fr.mem) (gas+3)
    have saved : Frame s b fractionRegs := (fr.weaken (by decide)).trans (keep.weaken (by decide))
    rw [internal (step%L.readMantissa _), BitVec.shiftLeft_zero, run]
    scan_segment L.nextMantissaByte_24 .. L.nextMantissaByte_32
    have link : CPU.returnPC ((b.put .X0 0).put .X17 ((b.put .X0 0).get .X0 +
        ((b.put .X0 0).get .X17 <<< 8))) .X30 = CPU.returnPC s .X30 := by
      simp [CPU.returnPC, get_put, saved.reg .X30 (by decide)]
    rw [link]
    refine ⟨_, rfl, (saved.put (by decide)).put (by decide), ?_⟩
    simp [get_put, acc, shiftByte]

private theorem nonzero (pos : s.get .X20 = .ofNat 64 (i+(k+1)))
    (endPtr : s.get .X19 = .ofNat 64 (i+(k+2))) (width : s.get .X15 = .ofNat 64 (k+2))
    (count : k = lowCount p) (fits : i+k < 65536) (zero : s.get .X23 = 0)
    (buf : bytesAt s i (littleEndian n (k+1))) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+47) pc%L.readPacked_40 s = segment g (CPU.returnPC s .X30) t ∧
      Frame s t (.X23 :: fractionRegs) ∧ t.get .X17 = .ofNat 64 (significant p n * 256) ∧
      t.get .X23 = signWord (n.testBit (p.width-1)) := by
  subst k
  obtain ⟨lo, hi⟩ : 0 < lowCount p ∧ lowCount p ≤ 6 := by cases p <;> decide
  rw [endian_last, bytesAt.append] at buf
  obtain ⟨bs, last⟩ := buf
  rw [show (littleEndian n (lowCount p)).length = lowCount p by simp [littleEndian]] at last
  obtain ⟨g, a, left, pre, fr, idx, acc, sign⟩ := highByte fits pos zero (bytesAt.cons.mp last).1 (gas+40)
  obtain ⟨letter, neg, rest⟩ := leading_spec p n
  rw [letter] at acc
  rw [neg] at sign
  rw [rest] at bs
  obtain ⟨u, rfl⟩ : ∃ u, g = u+3+6*lowCount p+1 := ⟨g-(4+6*lowCount p), by omega⟩
  obtain ⟨t, run, keep, val⟩ := fraction idx ((fr.reg _ (by decide)).trans endPtr)
    ((fr.reg _ (by decide)).trans width) fits lo acc (bs.same fr.mem) u
  have link : CPU.returnPC a .X30 = CPU.returnPC s .X30 := by rw [CPU.returnPC, fr.reg _ (by decide)]; rfl
  rw [link] at run
  exact ⟨u, t, by omega, pre.trans run, (fr.weaken (by decide)).trans (keep.weaken (by decide)), val,
    (keep.reg _ (by decide)).trans sign⟩

theorem readFloat (p : Precision) (bits : Nat) (lt : bits < 2^(p.width+8)) (gas : Nat)
    (fits : i+(lowCount p+2) ≤ 65536) (len : s.get .X15 = widthCode p)
    (pos : s.get .X19 = .ofNat 64 i) (buf : bytesAt s i (littleEndian bits (lowCount p+2))) :
    ∃ g t, gas ≤ g ∧ segment (gas+57) pc%L.readPacked s = segment g (CPU.returnPC s .X30) t ∧
      Frame s t loadRegs ∧ t.get .X19 = .ofNat 64 (i+(lowCount p+2)) ∧
      Number p (unpack p bits) t ∧ t.get .X23 = signWord (sign p bits) := by
  let e := bits / 2^p.width
  have bound : e < 256 := by
    unfold e
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_comm]
    rwa [Nat.pow_add] at lt
  rw [endian_last, bytesAt.append] at buf
  obtain ⟨bs, last⟩ := buf
  rw [show (littleEndian bits (lowCount p+1)).length = lowCount p+1 by simp [littleEndian],
    (lowCount_spec p).1] at last
  obtain ⟨a, pre, fr, zero, off, prev, hi⟩ := readStart (k := lowCount p + 1)
    (len.trans (width_size _)) pos (by omega) (bytesAt.cons.mp last).1 (gas+50)
  rw [ite_eq_right (by cases p <;> decide)] at pre
  have exponent : a.get .X14 = .ofNat 64 e := by
    rw [hi, widen_nat]
    exact congrArg (BitVec.ofNat 64) (Nat.mod_eq_of_lt bound)
  let b := compared (a.put .X17 0) .X14 0
  have init : Frame a b [.X17] := Frame.cmp (Frame.refl.put (by decide))
  have keep := fr.trans (init.weaken (by decide))
  have atEnd : b.get .X19 = .ofNat 64 (i+(lowCount p+2)) := (init.reg _ (by decide)).trans off
  have tag := (keep.reg .X15 (by decide)).trans len
  have sign0 := (init.reg .X23 (by decide)).trans zero
  have exp := (init.reg .X14 (by decide)).trans exponent
  have link : CPU.returnPC b .X30 = CPU.returnPC s .X30 := by rw [CPU.returnPC, keep.reg _ (by decide)]; rfl
  have test : b.equal = true ↔ e = 0 := by
    rw [show b = compared _ _ _ from rfl, compared_eq, get_put, ite_eq_right (by decide), exponent,
      beq_iff_eq, show (0 : Word) = .ofNat 64 0 from rfl, Store.ofNat_eq (by omega) (by decide)]
  rw [pre, internal (step%L.readPacked_28 _), internal (step%L.readPacked_32 _), internal (step%L.readPacked_36 _)]
  by_cases z : e = 0
  · rw [ite_eq_left (test.mpr z), internal (step%L.packedDone _), link]
    have mag : b.get .X17 = 0 := by simp [b, get_compared, get_put]
    rw [z] at exp
    unfold e at z
    rw [unpack, sign, z]
    exact ⟨gas+46, b, by omega, rfl, keep, atEnd, ⟨tag, exp, by rw [mag]; rfl⟩, sign0⟩
  rw [ite_eq_right (mt test.mp z)]
  obtain ⟨g, t, lo, run, endFrame, val, neg⟩ := nonzero
    ((init.reg _ (by decide)).trans prev) atEnd (tag.trans (width_size _)) (p := p) rfl
    (by omega) sign0 (bs.same keep.mem) gas
  rw [link] at run
  have fitsWord : significant p bits * 256 < 2^64 := by
    cases p <;> simp [significant, Precision.width] <;> omega
  have numeric : (t.get .X17).toNat = significant p bits * 256 := by
    rw [val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fitsWord]
  refine ⟨g, t, lo, run, keep.trans (endFrame.weaken (by decide)),
    (endFrame.reg _ (by decide)).trans atEnd, ?_, ?_⟩
  · unfold e at z
    rw [unpack]
    simp only [beq_iff_eq, z, ite_false]
    refine ⟨(endFrame.reg _ (by decide)).trans tag, ?_, numeric⟩
    rw [endFrame.reg _ (by decide), exp, BitVec.ofInt_natCast]
  · unfold e at z
    rw [Spec.MBF.sign, bne_iff_ne.mpr z, Bool.true_and]
    exact neg

theorem readPacked (gas : Nat) (fits : i + bytes v.kind ≤ 65536) (len : s.get .X15 = width v.kind)
    (pos : s.get .X19 = .ofNat 64 i) (buf : bytesAt s i (valueBytes v)) :
    ∃ g t, gas ≤ g ∧ segment (gas+57) pc%L.readPacked s = segment g (CPU.returnPC s .X30) t ∧
      Frame s t loadRegs ∧ t.get .X19 = .ofNat 64 (i+bytes v.kind) ∧ Holds t v := by
  cases v with
  | integer n =>
    obtain ⟨g, t, lo, run, fr, idx, val⟩ := readInteger n (gas+38) fits len pos buf
    exact ⟨g, t, by omega, run, fr, idx, val⟩
  | single f =>
    obtain ⟨g, t, lo, run, fr, idx, mag, neg⟩ :=
      readFloat .single f.bits.toNat f.bits.toNat_lt gas fits len pos buf
    exact ⟨g, t, lo, run, fr, idx, neg, mag⟩
  | double f =>
    obtain ⟨g, t, lo, run, fr, idx, mag, neg⟩ :=
      readFloat .double f.bits.toNat f.bits.toNat_lt gas fits len pos buf
    exact ⟨g, t, lo, run, fr, idx, neg, mag⟩

theorem readCall (gas : Nat) (pc : Int64) (fits : i + bytes v.kind ≤ 65536)
    (len : s.get .X15 = width v.kind) (pos : s.get .X19 = .ofNat 64 i)
    (buf : bytesAt s i (valueBytes v)) :
    ∃ g t, gas ≤ g ∧ segment (gas+57) pc%L.readPacked (s.put .X30 pc.toUInt64.toBitVec) = segment g pc t ∧
      Frame s t (.X30 :: loadRegs) ∧ t.get .X19 = .ofNat 64 (i+bytes v.kind) ∧ Holds t v := by
  let a := s.put .X30 pc.toUInt64.toBitVec
  have link : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, lo, run, fr, idx, val⟩ := readPacked gas fits ((link.reg _ (by decide)).trans len)
    ((link.reg _ (by decide)).trans pos) (buf.same link.mem)
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]] at run
  exact ⟨g, t, lo, run, (link.weaken (by decide)).trans (fr.weaken (by decide)), idx, val⟩

end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
