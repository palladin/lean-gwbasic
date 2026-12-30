import GWBasic.Proofs.Interactive.Format.Exponent

/-! The two comparisons select exponential notation when the
whole or fractional part would exceed the decimal width. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

open Display (Printable digit)
variable {n k i : Nat} {cs : List Char}

variable {a : Nat} {b : UInt8} {bs : List UInt8} {rs : List XReg}

variable {power : Int} {listing whole : Bool}

verify_pc L.testExponent_4 .. L.testExponent_48

def layoutPC (p : Precision) (power : Int) (cs : List Char) : Int64 :=
  if useExp p power cs then pc%L.scientific else fixedPC (power+1)

def pointAt (p : Precision) (power : Int) (cs : List Char) :=
  if useExp p power cs then power else power+1

abbrev selectRegs : List XReg := [.X0,.X8,.X16,.X19]

private theorem room (src : Input i cs s) (n : s.get .X6 = .ofNat 64 p.digits)
    (val : s.get .X16 = bias power) (lo : -56 ≤ power) (hi : power ≤ 50) (gas : Nat) :
    ∃ t, segment (gas+5) pc%L.testExponent_20 s =
      segment gas (if (cs.length : Int)-power > (p.digits : Int)+1 then pc%L.scientific else pc%L.testExponent_40) t ∧
      Frame s t [.X0,.X8] := by
  have count := digitCount p
  have fit := src.hi
  have diff : s.get .X21 - s.get .X20 = .ofNat 64 cs.length := by
    rw [src.start, src.stop, Nat.add_comm i, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have test : BitVec.ofNat 64 cs.length + 127#64 ≤ s.get .X16 + s.get .X6 ↔
      (cs.length : Int) - power ≤ (p.digits : Int)+1 := by
    rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_add, val, bias_nat (by omega) (by omega),
      n, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change (cs.length % 2^64 + 127) % 2^64 ≤ _ ↔ _
    omega
  scan_segment L.testExponent_20 .. L.testExponent_36
  simp only [get_put, compared_ge, diff, BitVec.shiftLeft_zero, ite_true,
    show XReg.X8 ≠ .X16 by decide, show XReg.X8 ≠ .X6 by decide, show XReg.X0 ≠ .X8 by decide, ite_false]
  by_cases large : (cs.length : Int)-power > (p.digits : Int)+1
  · rw [ite_eq_left (by simp [test]; omega), ite_eq_left large]
    refine ⟨_, rfl, ?_⟩
    keep_registers
  · rw [ite_eq_right (by simp [test]; omega), ite_eq_right large]
    refine ⟨_, rfl, ?_⟩
    keep_registers

theorem select (src : Input i cs s) (n : s.get .X6 = .ofNat 64 p.digits)
    (val : s.get .X16 = bias power) (lo : -56 ≤ power) (hi : power ≤ 50) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+12) pc%L.testExponent_4 s = segment g (layoutPC p power cs) t ∧
      Frame s t selectRegs ∧ t.get .X19 = 65408 ∧ t.get .X16 = bias (pointAt p power cs) := by
  have count := digitCount p
  have test : s.get .X6 + 128#64 ≤ s.get .X16 ↔ power ≥ (p.digits : Int) := by
    rw [BitVec.le_def, BitVec.toNat_add, val, bias_nat (by omega) (by omega), n, BitVec.toNat_ofNat]
    change (p.digits % 2^64 + 128) % 2^64 ≤ _ ↔ _
    omega
  let r := (s.put .X19 65408).put .X0 (s.get .X6 + 128)
  let t := compared r .X16 (r.get .X0)
  have prefixRun : segment (gas+12) pc%L.testExponent_4 s =
      segment (gas+8) (if power ≥ (p.digits : Int) then pc%L.scientific else pc%L.testExponent_20) t := by
    scan_segment L.testExponent_4 .. L.testExponent_16
    simp [t, r, get_put, compared_ge, test]
  have fr : Frame s t [.X0,.X19] := by unfold t r; keep_registers
  have pos : t.get .X19 = 65408 := by simp [t, r, get_compared, get_put]
  have exp := (fr.reg .X16 (by decide)).trans val
  rw [prefixRun, layoutPC, pointAt]
  by_cases wide : power ≥ (p.digits : Int)
  · have sci : useExp p power cs = true := by simp [useExp, wide]
    rw [ite_eq_left wide, ite_eq_left sci, ite_eq_left sci]
    exact ⟨gas+8, t, by omega, rfl, fr.weaken (by decide), pos, exp⟩
  rw [ite_eq_right wide]
  obtain ⟨u, run, fu⟩ := room (src.frame fr) ((fr.reg _ (by decide)).trans n) exp lo hi (gas+3)
  have first : Frame s u selectRegs := (fr.weaken (by decide)).trans (fu.weaken (by decide))
  have start := (fu.reg .X19 (by decide)).trans pos
  have get := (fu.reg .X16 (by decide)).trans exp
  rw [run]
  by_cases large : (cs.length : Int)-power > (p.digits : Int)+1
  · have sci : useExp p power cs = true := by simp [useExp, large]
    rw [ite_eq_left large, ite_eq_left sci, ite_eq_left sci]
    exact ⟨gas+3, u, by omega, rfl, first, start, get⟩
  have fixed : useExp p power cs = false := by simp [useExp]; omega
  rw [ite_eq_right large, fixed, fixedPC]
  simp only [Bool.false_eq_true, ite_false]
  scan_segment L.testExponent_40 .. L.testExponent_48
  have check : 129#64 ≤ bias (power+1) ↔ 0 < power+1 := by
    rw [BitVec.le_def, bias_nat (by omega) (by omega)]
    change 129 ≤ _ ↔ _
    omega
  rw [get, bias_add]
  by_cases neg : power+1 ≤ 0
  · rw [ite_eq_left (by simp [compared_ge, get_put, check]; omega), ite_eq_left neg]
    exact ⟨gas, _, Nat.le_refl _, rfl, (first.put (by decide)).cmp,
      by simp [get_compared, get_put, start], by simp [get_compared, get_put]⟩
  · rw [ite_eq_right (by simp [compared_ge, get_put, check]; omega), ite_eq_right neg]
    exact ⟨gas, _, Nat.le_refl _, rfl, (first.put (by decide)).cmp,
      by simp [get_compared, get_put, start], by simp [get_compared, get_put]⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
