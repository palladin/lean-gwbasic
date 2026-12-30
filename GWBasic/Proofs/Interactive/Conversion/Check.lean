import GWBasic.Proofs.Interactive.Conversion.Stage

/-! Integer endpoints and the canonical sign of zero. -/

namespace GWBasic.Proofs.Interactive.Entry

namespace Scan.Extended.Conversion
export GWBasic.Proofs.Interactive.Entry.Conversion
  (storage single_pack double_pack packHolds regs limit Carry Stage Checked valueRegs
    integer_small sign_zero zero_sign float_exponent)
end Scan.Extended.Conversion

both_images_in Scan.Extended
namespace Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open_packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

verify_pc L.converted .. L.checkZero_12

private theorem checkSign (s : CPU.State) (valid : s.get .X17 = 0 → s.get .X23 = 0) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.checkZero s = exec g (CPU.returnPC s .X30) t ∧ Frame s t [] := by
  scan_pc L.checkZero .. L.checkZero_4
  by_cases zero : s.get .X17 = 0#64
  · rw [ite_eq_right (by simp [compared_eq, zero])]
    scan_pc L.checkZero_8 .. L.checkZero_12
    have fr : Frame s ((compared s .X17 0).put .X23 0) [] := by
      refine ⟨rfl, ?_⟩
      intro r _
      rw [get_put, get_compared]
      split
      · subst r; exact (valid zero).symm
      · rfl
    rw [fr.ret]
    exact ⟨gas, _, Nat.le_refl _, rfl, fr⟩
  · rw [ite_eq_left (by simp [compared_eq, zero]), more (step%L.converted _)]
    exact ⟨gas+1, _, by omega, rfl, Frame.refl.cmp⟩

private theorem range (s : CPU.State) (gas : Nat) :
    ∃ t, exec (gas+4) pc%L.checkValue_8 s = exec gas (if limit s ≤ s.get .X17 then pc%L.overflow else pc%L.checkValue_24) t ∧
      Frame s t [.X0] := by
  scan_pc L.checkValue_8 .. L.checkValue_20
  simp [get_put, compared_ge, limit]
  refine ⟨_, rfl, ?_⟩
  keep_registers

def exitPC (r : Evaluation Value) (ret : Int64) : Int64 :=
  match r with
  | .error _ => pc%L.overflow
  | _ => ret

def Result (s : CPU.State) (r : Evaluation Value) : Prop :=
  r = .error .overflow ∨ Checked s r

theorem checkValue {result : Evaluation Value} (h : Stage s result) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+11) pc%L.checkValue s = exec g (exitPC result (CPU.returnPC s .X30)) t ∧
      Frame s t regs ∧ Result t result := by
  scan_pc L.checkValue .. L.checkValue_4
  let a := compared s .X15 2
  have cmp : Frame s a [] := Frame.refl.cmp
  by_cases int : s.get .X15 = 2#64
  · rw [ite_eq_right (by simp [compared_eq, int])]
    obtain ⟨u, test, fr⟩ := range a (gas+5)
    change ∃ g t, _ ∧ exec (gas+9) pc%L.checkValue_8 a = _ ∧ _
    rw [test]
    have prior : Frame s u [.X0] := (cmp.weaken (by decide)).trans fr
    cases h with
    | invalid _ large =>
      rw [ite_eq_left (show limit a ≤ a.get .X17 from large)]
      exact ⟨gas+5, u, by omega, rfl, prior.weaken (by decide), .inl rfl⟩
    | carry c => have := c.code; simp [int] at this
    | @ordinary v val =>
      cases v with
      | single | double =>
        have := GWBasic.Proofs.Interactive.Entry.Packed.Number.code val.2
        simp [int, widthCode] at this
      | integer n =>
        rw [ite_eq_right (show ¬limit a ≤ a.get .X17 from integer_small val), more (step%L.checkValue_24 _)]
        have ff : Frame s (u.put .X14 0) [.X0,.X14] := (prior.weaken (by decide)).put (by decide)
        have updated : Holds (u.put .X14 0) (.integer n) := by
          refine ⟨(ff.reg _ (by decide)).trans val.1, (ff.reg _ (by decide)).trans val.2.1, ?_⟩
          rw [ff.reg _ (by decide)]; exact val.2.2
        obtain ⟨g, t, fuel, run, ft⟩ := checkSign _ (zero_sign updated) gas
        rw [ff.ret] at run
        exact ⟨g, t, fuel, run, (ff.weaken (by decide)).trans (ft.weaken (by decide)),
          .inr (.ordinary (updated.frame ft) (by rw [ft.reg _ (by decide), get_put, ite_eq_left rfl]; decide))⟩
  · rw [ite_eq_left (by simp [compared_eq, int])]
    cases h with
    | invalid code _ => contradiction
    | ordinary val =>
      obtain ⟨g, t, fuel, run, ft⟩ := checkSign a (zero_sign (val.frame cmp)) (gas+5)
      have fr := cmp.trans ft
      exact ⟨g, t, by omega, run, fr.weaken (by decide),
        .inr (.ordinary (val.frame fr) (by rw [fr.reg _ (by decide)]; exact float_exponent val int))⟩
    | carry c =>
      obtain ⟨g, t, fuel, run, ft⟩ := checkSign a (fun eq => False.elim (c.nonzero eq)) (gas+5)
      have fr := cmp.trans ft
      exact ⟨g, t, by omega, run, fr.weaken (by decide), .inr (.carry (c.frame fr))⟩

end Conversion
end_images

end GWBasic.Proofs.Interactive.Entry
