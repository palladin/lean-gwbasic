import GWBasic.Proofs.Interactive.Conversion.Promote

/-! Widening a single preserves its sign and exponent, extending
the significand with 32 zero bits. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open_packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

verify_pc L.convert_24 .. L.convert_44

private theorem extended (w : UInt32) :
    (w.toUInt64 <<< 32).toNat = w.toNat * 4294967296 := by
  rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.shiftLeft_eq]
  change w.toNat * 4294967296 % 18446744073709551616 = _
  have := w.toNat_lt
  omega

theorem widenWord (w : UInt32) :
    let d := (w.toUInt64 <<< 32).toNat
    let x := unpack .single w.toNat
    let y := unpack .double d
    sign .double d = sign .single w.toNat ∧ y.e = x.e ∧
      y.m = x.m * 2^32 ∧ x.m * 2^32 < 2^64 := by
  simp only [extended, unpack, sign, Precision.width, Nat.testBit_eq_decide_div_mod_eq]
  have e : w.toNat * 4294967296 / 72057594037927936 = w.toNat / 16777216 := by omega
  have high : w.toNat * 4294967296 / 36028797018963968 = w.toNat / 8388608 := by omega
  simp only [e, high]
  by_cases zero : w.toNat / 16777216 = 0
  · simp only [zero, BEq.rfl, ite_true]; simp
  · simp only [beq_eq_false_iff_ne.mpr zero, Bool.false_eq_true, ite_false]
    simp
    omega

theorem widen {f : Spec.MBF32} (val : Holds s (.single f)) (dest : s.get .X8 = 8) (gas : Nat) :
    ∃ t, exec (gas+6) pc%L.convert_24 s = exec gas (CPU.returnPC s .X30) t ∧
      Frame s t regs ∧ Holds t (.double ⟨f.bits.toUInt64 <<< 32⟩) := by
  obtain ⟨sg, exp, mag, fits⟩ := widenWord f.bits
  have input : Number .single (unpack .single f.bits.toNat) s := val.2
  have shift : (s.get .X17 <<< (32 : Nat)).toNat =
      (unpack .double (f.bits.toUInt64 <<< 32).toNat).m := by
    rw [BitVec.toNat_shiftLeft, input.mantissa, Nat.shiftLeft_eq, mag, Nat.mod_eq_of_lt fits]
  scan_pc L.convert_24 .. L.convert_36
  rw [ite_eq_right (by simp [compared_eq, get_put, dest])]
  scan_pc L.convert_40 .. L.convert_44
  simp only [get_put, get_compared, CPU.returnPC, show XReg.X15 ≠ .X30 by decide,
    show XReg.X20 ≠ .X30 by decide, show XReg.X17 ≠ .X30 by decide, show XReg.X15 ≠ .X17 by decide,
    show XReg.X20 ≠ .X17 by decide, ite_true, ite_false]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · keep_registers
  · rw [Value.negative, sg]
    simp only [get_put, get_compared, reduceCtorEq, ite_false]
    exact val.1
  · simp [get_put, get_compared, dest, widthCode]
  · rw [exp]
    simp only [get_put, get_compared, reduceCtorEq, ite_false]
    exact input.exponent
  · rw [get_put, ite_eq_left rfl]
    change ((0 : Word) + (s.get .X17 <<< (32 : Nat))).toNat = _
    rw [show (0 : Word) = 0#64 from rfl, BitVec.zero_add, shift]

end Conversion
end_images

end GWBasic.Proofs.Interactive.Entry
