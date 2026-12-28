import GWBasic.Proofs.Interactive.Format.Up

/-! The immediates in the two scale loops encode the MBF predecessors
of the decimal endpoints. The initial decimal power is biased by 128. -/

namespace GWBasic.Proofs.Interactive.Entry.Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open Packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

verify_pc 8736 .. 8800
verify_pc 8840 .. 8896

abbrev initRegs : List XReg := [.X0,.X6,.X8,.X16]

set_option maxHeartbeats 1500000 in
theorem initUpper (code : s.get .X15 = widthCode p) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+12) 8736 s = segment g 8804 t ∧
      Frame s t initRegs ∧ Endpoint (upper p) t ∧ t.get .X16 = bias (p.digits - 1) := by
  segment_pc 8736 .. 8740
  cases p with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, code, widthCode]), upper_s]
    segment_pc 8784 .. 8800
    refine ⟨_, _, by omega, rfl, ?_, ⟨?_, ?_⟩, ?_⟩
    · keep_registers
    all_goals simp [get_put] <;> rfl
  | double =>
    rw [ite_eq_right (by simp [compared_eq, code, widthCode]), upper_d]
    segment_pc 8744 .. 8780
    refine ⟨_, _, by omega, rfl, ?_, ⟨?_, ?_⟩, ?_⟩
    · keep_registers
    all_goals simp [get_put] <;> rfl

set_option maxHeartbeats 1500000 in
theorem initLower (code : s.get .X15 = widthCode p) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+11) 8840 s = segment g 8900 t ∧
      Frame s t [.X0,.X6,.X8] ∧ Endpoint (lower p) t := by
  segment_pc 8840 .. 8844
  cases p with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, code, widthCode]), lower_s]
    segment_pc 8884 .. 8896
    refine ⟨_, _, by omega, rfl, ?_, ⟨?_, ?_⟩⟩
    · keep_registers
    all_goals simp [get_put] <;> rfl
  | double =>
    rw [ite_eq_right (by simp [compared_eq, code, widthCode]), lower_d]
    segment_pc 8848 .. 8880
    refine ⟨_, _, by omega, rfl, ?_, ⟨?_, ?_⟩⟩
    · keep_registers
    all_goals simp [get_put] <;> rfl

end GWBasic.Proofs.Interactive.Entry.Format
