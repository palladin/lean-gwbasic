import GWBasic.Proofs.Interactive.Format.Up

/-! The immediates in the two scale loops encode the MBF predecessors
of the decimal endpoints. The initial decimal power is biased by 128. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

verify_pc L.format_16 .. L.upperSingle_16
verify_pc L.upperDone_4 .. L.lowerSingle_12

abbrev initRegs : List XReg := [.X0,.X6,.X8,.X16]

set_option maxHeartbeats 1500000 in
theorem initUpper (code : s.get .X15 = widthCode p) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+12) pc%L.format_16 s = segment g pc%L.upperTest t ∧
      Frame s t initRegs ∧ Endpoint (upper p) t ∧ t.get .X16 = bias (p.digits - 1) := by
  scan_segment L.format_16 .. L.format_20
  cases p with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, code, widthCode]), upper_s]
    scan_segment L.upperSingle .. L.upperSingle_16
    refine ⟨_, _, by omega, rfl, ?_, ⟨?_, ?_⟩, ?_⟩
    · keep_registers
    all_goals simp [get_put] <;> rfl
  | double =>
    rw [ite_eq_right (by simp [compared_eq, code, widthCode]), upper_d]
    scan_segment L.format_24 .. L.format_60
    refine ⟨_, _, by omega, rfl, ?_, ⟨?_, ?_⟩, ?_⟩
    · keep_registers
    all_goals simp [get_put] <;> rfl

set_option maxHeartbeats 1500000 in
theorem initLower (code : s.get .X15 = widthCode p) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+11) pc%L.upperDone_4 s = segment g pc%L.lowerTest t ∧
      Frame s t [.X0,.X6,.X8] ∧ Endpoint (lower p) t := by
  scan_segment L.upperDone_4 .. L.upperDone_8
  cases p with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, code, widthCode]), lower_s]
    scan_segment L.lowerSingle .. L.lowerSingle_12
    refine ⟨_, _, by omega, rfl, ?_, ⟨?_, ?_⟩⟩
    · keep_registers
    all_goals simp [get_put] <;> rfl
  | double =>
    rw [ite_eq_right (by simp [compared_eq, code, widthCode]), lower_d]
    scan_segment L.upperDone_12 .. L.upperDone_44
    refine ⟨_, _, by omega, rfl, ?_, ⟨?_, ?_⟩⟩
    · keep_registers
    all_goals simp [get_put] <;> rfl

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
