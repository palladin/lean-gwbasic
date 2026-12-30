import GWBasic.Proofs.Interactive.Display.Trace
import GWBasic.Proofs.Interactive.Packed.Code
import GWBasic.Proofs.Interactive.Packed.Format

/-! Rounding at an MBF store uses ties to even. For display, the
same subroutine is entered at the instruction selecting ties up. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
variable {s t : CPU.State} {prec : Precision} {x : Magnitude}

verify_pc L.roundStorage .. L.roundMantissa_28
verify_pc L.roundMantissa_32 .. L.roundIncrement_20
verify_pc L.roundIncrement_24 .. L.roundReady_4

def mathRegs : List XReg := [.X0, .X14, .X17, .X19, .X20, .X21, .X22]
def workRegs : List XReg := [.X0, .X19, .X20, .X21, .X22]

namespace Rounding

def up (even : Bool) (m : Nat) :=
  m % 256 > 128 || (m % 256 == 128 && (!even || m / 256 % 2 == 1))

def entry (even : Bool) : Int64 := if even then pc%L.roundStorage else pc%L.roundDisplay

private theorem mode (even : Bool) (s : CPU.State) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+2) (entry even) s = segment g pc%L.roundMantissa t ∧
      Frame s t [.X22] ∧ (t.get .X22 = 0 ↔ even = true) := by
  cases even with
  | false =>
    rw [entry, ite_eq_right (by decide), internal (step%L.roundDisplay _)]
    refine ⟨_, _, by omega, rfl, Frame.refl.put (by decide), ?_⟩
    simp [get_put]
  | true =>
    rw [entry, ite_eq_left rfl]
    scan_segment L.roundStorage .. L.roundStorage_4
    refine ⟨_, _, by omega, rfl, Frame.refl.put (by decide), ?_⟩
    simp [get_put]

theorem prepare (even : Bool) (s : CPU.State) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+5) (entry even) s = segment g pc%L.roundMantissa_12 t ∧
      Frame s t workRegs ∧ t.get .X0 = 256 ∧ (t.get .X22 = 0 ↔ even = true) ∧
      (t.get .X20).toNat = (s.get .X17).toNat / 256 ∧
      (t.get .X19).toNat = (s.get .X17).toNat % 256 := by
  obtain ⟨g, t, enough, run, fr, test⟩ := mode even s (gas+3)
  obtain ⟨k, rfl⟩ := splitGas g 3
  rw [run]
  scan_segment L.roundMantissa .. L.roundMantissa_8
  refine ⟨k, _, by omega, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((fr.weaken (by decide)).put (by decide)).put (by decide)).put (by decide)
  · simp [get_put]
  · simp only [get_put, ite_false, reduceCtorEq, test]
  · simp only [get_put, ite_true, ite_false, reduceCtorEq, fr.reg .X17 (by decide), BitVec.toNat_udiv]
    rfl
  · simp only [get_put, ite_true, ite_false, reduceCtorEq, fr.reg .X17 (by decide),
      BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv]
    have := (s.get .X17).isLt
    change (2^64 - ((s.get .X17).toNat / 256 * 256) % 2^64 + (s.get .X17).toNat) % 2^64 = _
    omega

private theorem even_test (x : Word) :
    x = ((x / 2) <<< (1 : Nat)) ↔ x.toNat % 2 ≠ 1 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_udiv, Nat.shiftLeft_eq]
  have := x.isLt
  change x.toNat = x.toNat / 2 * 2 % 2^64 ↔ _
  omega

private theorem tie (s : CPU.State) (gas : Nat) :
    ∃ t, Frame s t [.X19, .X21] ∧ segment (gas+4) pc%L.roundMantissa_32 s =
        segment gas (if (s.get .X20).toNat % 2 = 1 then pc%L.roundIncrement else pc%L.roundReady) t := by
  scan_segment L.roundMantissa_32 .. L.roundMantissa_44
  let v := (s.put .X21 2).put .X19 (s.get .X20 / 2)
  refine ⟨compared v .X20 (v.get .X19 <<< (1 : Nat)), ?_, ?_⟩
  · exact ((Frame.refl.put (by decide)).put (by decide)).cmp
  · simp only [v, compared_eq, get_put, ite_true, ite_false, reduceCtorEq, beq_iff_eq,
      even_test, ne_eq, ite_not]

theorem choose {even : Bool} {m : Nat}
    (mode : s.get .X22 = 0 ↔ even = true)
    (whole : (s.get .X20).toNat = m / 256) (tail : (s.get .X19).toNat = m % 256)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+9) pc%L.roundMantissa_12 s =
        segment g (if up even m then pc%L.roundIncrement else pc%L.roundReady) t ∧ Frame s t [.X19, .X21] := by
  have cmp : 128 ≤ s.get .X19 ↔ 128 ≤ m % 256 := by rw [BitVec.le_def, tail]; rfl
  have eq : s.get .X19 = 128 ↔ m % 256 = 128 := by rw [← BitVec.toNat_inj, tail]; rfl
  scan_segment L.roundMantissa_12 .. L.roundMantissa_16
  by_cases small : 128 ≤ m % 256
  · have ge := cmp.mpr small
    rw [ite_eq_right (by simp only [compared_ge, ge, decide_true]; decide), internal (step%L.roundMantissa_20 _)]
    by_cases exactTie : m % 256 = 128
    · have half := eq.mpr exactTie
      rw [ite_eq_right (by simp [compared_eq, half])]
      scan_segment L.roundMantissa_24 .. L.roundMantissa_28
      cases even with
      | false =>
        have ne : s.get .X22 ≠ 0#64 := fun h => Bool.false_ne_true (mode.mp h)
        rw [ite_eq_left (by simp [compared_eq, get_compared, ne]),
          ite_eq_left (show up false m = true from by simp [up, exactTie])]
        exact ⟨_, _, by omega, rfl, Frame.refl.cmp.cmp⟩
      | true =>
        have zero := mode.mpr rfl
        rw [ite_eq_right (by simp [compared_eq, get_compared, zero])]
        let t := compared (compared s .X19 128) .X22 0
        obtain ⟨u, fr, run⟩ := tie t gas
        have old : (t.get .X20).toNat = m / 256 := whole
        rw [old] at run
        have up' : up true m = true ↔ m / 256 % 2 = 1 := by simp [up, exactTie]
        simp only [up']
        exact ⟨gas, u, Nat.le_refl _, run, Frame.refl.cmp.cmp.trans fr⟩
    · have ne : s.get .X19 ≠ 128#64 := mt eq.mp exactTie
      have yes : up even m = true := by
        have : m % 256 > 128 := by omega
        simp [up, this]
      rw [ite_eq_left (by simp [compared_eq, ne]), ite_eq_left yes]
      exact ⟨_, _, by omega, rfl, Frame.refl.cmp⟩
  · have lt := mt cmp.mp small
    have no : ¬up even m = true := by
      have : ¬m % 256 > 128 := by omega
      have ne : m % 256 ≠ 128 := by omega
      simp [up, this, ne]
    rw [ite_eq_left (by simp only [compared_ge, decide_eq_false lt]; rfl), ite_eq_right no]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp⟩

end Rounding
end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
