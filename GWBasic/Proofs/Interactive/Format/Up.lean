import GWBasic.Proofs.Interactive.Format.Down

/-! Scale up from a rounded intermediate, stopping at the lower
endpoint. The score proves that even the smallest nonzero value
at binary exponent one fits the recursion bound. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

verify_pc L.scaleUp .. L.scaleUp_8

variable {power : Int}

private theorem increase (regs : Number p x s) (h : Normal p x.m)
    (val : s.get .X16 = bias power) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+28) pc%L.scaleUp s = segment g pc%L.lowerTest t ∧
      Frame s t loopRegs ∧ Number p (x.timesTen p) t ∧ t.get .X16 = bias (power-1) := by
  have link : Frame s (s.put .X30 pc%L.scaleUp_4) [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, enough, fr, next, run⟩ := Multiply.multiply (regs.frame link) h (gas+2)
  have pc : CPU.returnPC (s.put .X30 pc%L.scaleUp_4) .X30 = pc%L.scaleUp_4 := by
    rw [CPU.returnPC, get_put, ite_eq_left rfl]; rfl
  obtain ⟨k, rfl⟩ := splitGas g 2
  rw [pc] at run
  rw [internal (step%L.scaleUp _), run]
  scan_segment L.scaleUp_4 .. L.scaleUp_8
  have step : Frame t (t.put .X16 (t.get .X16 - 1)) [.X16] := Frame.refl.put (by decide)
  refine ⟨_, _, by omega, rfl, ((link.weaken (by decide)).trans
    (fr.weaken (by decide))).trans (step.weaken (by decide)), next.frame step, ?_⟩
  rw [get_put, ite_eq_left rfl, fr.reg _ (by decide), link.reg _ (by decide), val,
    bias, bias, ← Int.add_sub_assoc, Int.sub_eq_add_neg, BitVec.ofInt_add (128+power) (-1),
    BitVec.sub_eq_add_neg]
  rfl

theorem up (fuel k : Nat) (regs : Number p x s) (test : Endpoint (lower p) s)
    (val : s.get .X16 = bias power) (h : Bounded p x)
    (small : k ≤ fuel) (enough : 716 ≤ score p x + 13*(k : Int))
    (budget : reserve + 33*k + 5 ≤ gas) :
    let (y, a) := scaleUp p (lower p) fuel x power
    ∃ g t, reserve ≤ g ∧ segment gas pc%L.lowerTest s = segment g pc%L.lowerDone t ∧ Frame s t loopRegs ∧
      Number p y t ∧ t.get .X16 = bias a ∧ Bounded p y ∧
      power-k ≤ a ∧ a ≤ power ∧ greater (lower p) y = false := by
  induction fuel generalizing k s x power gas with
  | _ =>
    obtain ⟨i, rfl⟩ := splitGas gas 5
    have limits := limits p
    have hi := h.2.2.1
    obtain ⟨g, u, spare, run, fr⟩ := lowerTest regs test h.2.1 (by omega) i
    have count := (fr.reg .X16 (by decide)).trans val
    by_cases low : greater (lower p) x = true
    · rw [ite_eq_left low] at run
      have gt := above.mp low
      have scoreHi := (score_bounds (x := x) h.1).2
      first
      | omega
      | rename_i fuel ih
        rw [scaleUp, ite_eq_left low]
        obtain ⟨j, rfl⟩ := splitGas g 28
        obtain ⟨l, v, left, step, fv, next, exp⟩ := increase (regs.frame fr) h.1 count j
        have growth := score_step (x := x) h.1
        have prior : Frame s v loopRegs := (fr.weaken (by decide)).trans fv
        obtain ⟨q, t, room, done, ft, number, value, ok, bot, top, last⟩ :=
          ih (k-1) next (test.frame prior) exp (h.step low) (by omega)
            (by omega) (gas := l) (by omega)
        exact ⟨q, t, room, run.trans (step.trans done), prior.trans ft, number, value, ok,
          by omega, by omega, last⟩
    · rw [ite_eq_right low] at run
      rw [scaleUp]
      try rw [ite_eq_right low]
      exact ⟨g, u, by omega, run, fr.weaken (by decide), regs.frame fr, count,
        h, by omega, by omega, Bool.eq_false_iff.mpr low⟩

theorem ready (h : Bounded p x) (lo : greater (lower p) x = false) :
    Ready p (x.rounded p false) := by
  obtain ⟨bound, hi⟩ := h.round
  refine ⟨bound.1, ?_, hi⟩
  have cmp : (lower p).e ≤ x.e ∧ (x.e = (lower p).e → (lower p).m ≤ x.m) := by
    simp [greater] at lo
    omega
  apply Bool.eq_false_iff.mpr
  intro bad
  rw [above, round_formula] at bad
  cases p <;> simp [lower_s, lower_d, Precision.width] at bad cmp <;>
    split at bad <;> simp at bad <;> omega

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
