import GWBasic.Proofs.Text.Packed
import GWBasic.Proofs.Interactive.Writes

/-! Shared numeric storage and conversion routines. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

namespace Packed

verify_pc L.writePacked .. L.writeMantissa_36

abbrev prefixCost : Nat := 0

theorem beginInteger (s : CPU.State) (code : s.get .X15 = 2) (gas : Nat) :
    exec (gas+3+prefixCost) pc%L.writePacked s =
      exec gas pc%L.writeInt16 (compared (s.put .X0 256) .X15 2) := by
  rw [show prefixCost = 0 by rfl, Nat.add_zero]
  scan_pc L.writePacked .. L.writePacked_8
  rw [ite_eq_left (by simp [compared_eq, get_put, code])]

theorem beginFloat (s : CPU.State) (code : s.get .X15 ≠ 2#64) (_ : s.get .X15 ≠ 1#64) (gas : Nat) :
    exec (gas+5+prefixCost) pc%L.writePacked s =
      let t := compared (s.put .X0 256) .X15 2
      let u := t.put .X17 (t.get .X17 / t.get .X0)
      exec gas pc%L.writeMantissa (u.put .X21 (u.get .X15 - 2)) := by
  rw [show prefixCost = 0 by rfl, Nat.add_zero]
  scan_pc L.writePacked .. L.writePacked_8
  rw [ite_eq_right (by simp [compared_eq, get_put, code])]
  scan_pc L.writePacked_12 .. L.writePacked_16 <;> rfl

end Packed

namespace Scan.Extended.Packed

/- The extended routine first tests for a one-byte string.
Every numeric payload skips the string store. -/
verify_text L.writePacked .. L.writePacked_4
verify_text L.writeNumeric .. L.writeMantissa_36

abbrev prefixCost : Nat := 2

theorem beginInteger (s : CPU.State) (code : s.get .X15 = 2) (gas : Nat) :
    exec (gas+3+prefixCost) textpc%L.writePacked s =
      exec gas textpc%L.writeInt16 (compared (s.put .X0 256) .X15 2) := by
  unfold prefixCost
  scan_pc L.writePacked .. L.writePacked_4
  rw [ite_eq_left (by simp [compared_eq, code])]
  scan_pc L.writeNumeric .. L.writeNumeric_8
  rw [ite_eq_left (by simp [compared_eq, get_put, get_compared, code])] <;> rfl

theorem beginFloat (s : CPU.State) (code : s.get .X15 ≠ 2#64) (numeric : s.get .X15 ≠ 1#64) (gas : Nat) :
    exec (gas+5+prefixCost) textpc%L.writePacked s =
      let t := compared (s.put .X0 256) .X15 2
      let u := t.put .X17 (t.get .X17 / t.get .X0)
      exec gas textpc%L.writeMantissa (u.put .X21 (u.get .X15 - 2)) := by
  unfold prefixCost
  scan_pc L.writePacked .. L.writePacked_4
  rw [ite_eq_left (by simp [compared_eq, numeric])]
  scan_pc L.writeNumeric .. L.writeNumeric_8
  rw [ite_eq_right (by simp [compared_eq, get_put, get_compared, code])]
  scan_pc L.writeNumeric_12 .. L.writeNumeric_16 <;> rfl

end Scan.Extended.Packed

both_images_in Scan.Extended
namespace Packed

verify_pc L.writeMantissa_40 .. L.writePair_24
verify_pc L.normalise .. L.pairReady_4
verify_pc L.lowLimb .. L.shiftMagnitude_16
verify_pc L.fitPrecision .. L.normalDone
verify_pc L.divideTen .. L.divDone
verify_pc L.multiplyTen .. L.multiplyTen_52
verify_pc L.mulSingle .. L.mulDone

end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
