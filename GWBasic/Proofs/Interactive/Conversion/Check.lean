import GWBasic.Proofs.Interactive.Conversion.Stage

/-! Integer endpoints and the canonical sign of zero. -/

namespace GWBasic.Proofs.Interactive.Entry.Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open Packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

verify_pc 9776 .. 9820

private theorem checkSign (s : CPU.State) (valid : s.get .X17 = 0 → s.get .X23 = 0) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) 9808 s = exec g (CPU.returnPC s .X30) t ∧ Frame s t [] := by
  execute_pc 9808 .. 9812
  by_cases zero : s.get .X17 = 0#64
  · rw [ite_eq_right (by simp [compared_eq, zero])]
    execute_pc 9816 .. 9820
    have fr : Frame s ((compared s .X17 0).put .X23 0) [] := by
      refine ⟨rfl, ?_⟩
      intro r _
      rw [get_put, get_compared]
      split
      · subst r; exact (valid zero).symm
      · rfl
    rw [fr.ret]
    exact ⟨gas, _, Nat.le_refl _, rfl, fr⟩
  · rw [ite_eq_left (by simp [compared_eq, zero]), more (at9776 _)]
    exact ⟨gas+1, _, by omega, rfl, Frame.refl.cmp⟩

private theorem range (s : CPU.State) (gas : Nat) :
    ∃ t, exec (gas+4) 9788 s = exec gas (if limit s ≤ s.get .X17 then 11716 else 9804) t ∧
      Frame s t [.X0] := by
  execute_pc 9788 .. 9800
  simp [get_put, compared_ge, limit]
  refine ⟨_, rfl, ?_⟩
  keep_registers

def exitPC (r : Evaluation Value) (ret : Int64) : Int64 :=
  match r with
  | .error _ => 11716
  | _ => ret

def Result (s : CPU.State) (r : Evaluation Value) : Prop :=
  r = .error .overflow ∨ Checked s r

theorem checkValue {result : Evaluation Value} (h : Stage s result) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+11) 9780 s = exec g (exitPC result (CPU.returnPC s .X30)) t ∧
      Frame s t regs ∧ Result t result := by
  execute_pc 9780 .. 9784
  let a := compared s .X15 2
  have cmp : Frame s a [] := Frame.refl.cmp
  by_cases int : s.get .X15 = 2#64
  · rw [ite_eq_right (by simp [compared_eq, int])]
    obtain ⟨u, test, fr⟩ := range a (gas+5)
    change ∃ g t, _ ∧ exec (gas+9) 9788 a = _ ∧ _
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
        have := Number.code val.2
        simp [int, widthCode] at this
      | integer n =>
        rw [ite_eq_right (show ¬limit a ≤ a.get .X17 from integer_small val), more (at9804 _)]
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

end GWBasic.Proofs.Interactive.Entry.Conversion
