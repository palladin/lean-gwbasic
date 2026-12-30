import GWBasic.Proofs.Interactive.Assignment.Encode

/-! A scalar store accepts both signs. A negative floating value
retains the high bit, while a negative integer is written in two's
complement. The output relation describes every byte written. -/

namespace GWBasic.Proofs.Interactive.Entry

namespace Scan.Extended.Packed
export GWBasic.Proofs.Interactive.Entry.Packed
  (Holds bytes negativeBytes negativeEncoded singleStorage doubleStorage
    signWord storable_unpack int16 unsigned16)
end Scan.Extended.Packed

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value)
open Spec.MBF (Precision Magnitude pack unpack sign)

variable {s : CPU.State} {v : Value} {a k n gas : Nat} {prec : Precision} {x : Magnitude}

private theorem writeNegative (pos : s.get .X19 = .ofNat 64 a) (fits : a+(k+2) ≤ 65536)
    (code : s.get .X15 = .ofNat 64 (k+2)) (width : k = 2 ∨ k = 6)
    (sg : s.get .X23 = 1) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Writes s t a (negativeBytes k ((s.get .X17).toNat/256) (s.get .X14))
      clobbered ∧ t.get .X19 = .ofNat 64 (a+(k+2)) ∧ exec (gas+80) pc%L.writePacked s = exec g (CPU.returnPC s .X30) t := by
  obtain ⟨l, budget⟩ : ∃ l, gas ≤ l ∧ gas+80 = l+9+7*k+5+prefixCost :=
    ⟨gas+66-7*k-prefixCost, by unfold prefixCost;omega⟩
  obtain ⟨v, fr, base, count, mag, run⟩ := startFloat s code width (l+9+7*k)
  obtain ⟨t, low, addr, quotient, go⟩ := store_low ((fr.reg _ (by decide)).trans pos)
    (by omega) base count (by omega) (by omega) (l+9)
  have sign : t.get .X23 = 1 := (low.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans sg)
  have exp : t.get .X14 = s.get .X14 := (low.reg _ (by decide)).trans (fr.reg _ (by decide))
  have topWord : t.get .X17 = .ofNat 64 ((s.get .X17).toNat / 256 / 256^k) := by
    rw [← mag, ← quotient]; simp
  have cmp : Frame t (compared t .X23 0) [] := Frame.refl.cmp
  obtain ⟨u, high, finish, done⟩ := pair ((cmp.reg _ (by decide)).trans addr) (by omega) l
  rw [get_compared, get_compared, topWord, exp] at high
  rw [cmp.ret, low.ret, fr.ret] at done
  rw [mag] at low
  rw [budget.2, run, go]
  scan_pc L.writeMantissa_28 .. L.writeMantissa_32
  rw [ite_eq_left (by simp [compared_eq, sign]), done]
  refine ⟨l, u, budget.1, ?_, by rw [← Nat.add_assoc]; exact finish, rfl⟩
  have prior : Writes s t a (littleEndian ((s.get .X17).toNat / 256) k) clobbered :=
    (low.weaken (by decide)).before (fr.weaken (by decide))
  apply prior.join
  simpa only [littleEndian, List.length_map, List.length_range] using
    (high.weaken (more := clobbered) (by decide)).before (cmp.weaken (by decide))

private theorem floatValue {neg : Bool} (val : Number prec x s) (valid : Storable prec x)
    (pos : s.get .X19 = .ofNat 64 a) (fits : a+(lowCount prec+2) ≤ 65536)
    (sg : s.get .X23 = signWord neg) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Writes s t a (valueBytes (pack prec neg x)) clobbered ∧
      t.get .X19 = .ofNat 64 (a+(lowCount prec+2)) ∧ exec (gas+80) pc%L.writePacked s = exec g (CPU.returnPC s .X30) t := by
  have exp : s.get .X14 = .ofNat 64 x.e.toNat := by
    rw [val.exponent, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg valid.nonnegative]
  have code := val.code.trans (width_size _)
  cases neg with
  | false =>
    obtain ⟨j,le,eq⟩ : ∃ j, gas ≤ j ∧ gas+80 = j+payloadCost :=
      ⟨gas+80-payloadCost,by unfold payloadCost;omega⟩
    obtain ⟨g, t, lo, write, finish, run⟩ := write_float pos fits code (lowCount_width prec) sg j
    rw [←eq] at run
    rw [val.mantissa, exp, encoded_float valid] at write
    exact ⟨g, t, Nat.le_trans le lo, write, finish, run⟩
  | true =>
    obtain ⟨g, t, lo, write, finish, run⟩ := writeNegative pos fits code (lowCount_width prec) sg gas
    rw [val.mantissa, exp, negativeEncoded valid] at write
    exact ⟨g, t, lo, write, finish, run⟩

private theorem signedInteger (pos : s.get .X19 = .ofNat 64 a) (fits : a+2 ≤ 65536)
    (code : s.get .X15 = 2) (sg : s.get .X23 = 1) (gas : Nat) :
    ∃ t, Writes s t a (littleEndian (0 - s.get .X17).toNat 2) clobbered ∧
      t.get .X19 = .ofNat 64 (a+2) ∧ exec (gas+15+prefixCost) pc%L.writePacked s = exec gas (CPU.returnPC s .X30) t := by
  rw [beginInteger _ code]
  scan_pc L.writeInt16 .. L.writeInt16_4
  rw [ite_eq_right (by simp [compared_eq, get_compared, get_put, sg])]
  let b := compared (compared (s.put .X0 256) .X15 2) .X23 0
  let c := (b.put .X20 0).put .X17 (0 - s.get .X17)
  let u := c.put .X14 (c.get .X17 / c.get .X0)
  have fr : Frame s u [.X0,.X14,.X17,.X20] := by unfold u c b; keep_registers
  obtain ⟨t, written, finish, run⟩ := pair ((fr.reg _ (by decide)).trans pos) fits gas
  have high : u.get .X14 = (0 - s.get .X17) / 256 := by simp [u, c, b, get_put, get_compared]
  have low : u.get .X17 = 0 - s.get .X17 := by simp [u, c, get_put]
  rw [high, low, bytes_two] at written
  rw [fr.ret] at run
  scan_pc L.writeInt16_8 .. L.int16Bytes
  simp only [get_put, get_compared, ite_true, ite_false, reduceCtorEq, BitVec.shiftLeft_zero]
  simp only [u, c, b, get_put, get_compared, ite_true, ite_false, reduceCtorEq] at run
  exact ⟨t, (written.weaken (by decide)).before (fr.weaken (by decide)), finish, run⟩

private theorem integerValue {z : Int16} (val : Holds s (.integer z))
    (pos : s.get .X19 = .ofNat 64 a) (fits : a+2 ≤ 65536) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Writes s t a (valueBytes (.integer z)) clobbered ∧
      t.get .X19 = .ofNat 64 (a+2) ∧ exec (gas+80) pc%L.writePacked s = exec g (CPU.returnPC s .X30) t := by
  have signed := int16 z
  have bound := z.toUInt16.toNat_lt
  by_cases small : z.toUInt16.toNat < 32768
  · rw [ite_eq_left small] at signed
    have sg : s.get .X23 = 0 := by
      have ne : ¬z < 0 := by rw [Int16.lt_iff_toInt_lt, signed]; simp
      simp [val.1, signWord, Value.negative, ne]
    obtain ⟨j,le,eq⟩ : ∃ j, gas ≤ j ∧ gas+80 = j+13+prefixCost :=
      ⟨gas+67-prefixCost,by unfold prefixCost;omega⟩
    obtain ⟨t, write, finish, run⟩ := write_integer pos fits val.2.1 sg j
    rw [←eq] at run
    rw [val.2.2, unsigned16 _ small] at write
    exact ⟨j, t, le, write, finish, run⟩
  · rw [ite_eq_right small] at signed
    have sg : s.get .X23 = 1 := by
      have neg : z < 0 := by rw [Int16.lt_iff_toInt_lt, signed]; change _ < 0; omega
      simp [val.1, signWord, Value.negative, neg]
    obtain ⟨j,le,step⟩ : ∃ j, gas ≤ j ∧ gas+80 = j+15+prefixCost :=
      ⟨gas+65-prefixCost,by unfold prefixCost;omega⟩
    obtain ⟨t, write, finish, run⟩ := signedInteger pos fits val.2.1 sg j
    rw [←step] at run
    have eq : (0 - s.get .X17).toNat % 256^2 = z.toUInt16.toNat % 256^2 := by
      rw [BitVec.toNat_sub, val.2.2]
      change (2^64 - z.toInt.natAbs + 0) % 2^64 % 256^2 = _
      omega
    rw [low_bytes 2 eq] at write
    exact ⟨j, t, le, write, finish, run⟩

theorem writeValue (val : Holds s v) (pos : s.get .X19 = .ofNat 64 a)
    (fits : a+bytes v.kind ≤ 65536) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Writes s t a (valueBytes (storageValue v)) clobbered ∧
      t.get .X19 = .ofNat 64 (a+bytes v.kind) ∧ exec (gas+80) pc%L.writePacked s = exec g (CPU.returnPC s .X30) t := by
  cases v with
  | integer z => exact integerValue val pos fits gas
  | single w =>
    rw [singleStorage]
    exact floatValue val.2 (storable_unpack _ _ w.bits.toNat_lt) pos fits val.1 gas
  | double w =>
    rw [doubleStorage]
    exact floatValue val.2 (storable_unpack _ _ w.bits.toNat_lt) pos fits val.1 gas

end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
