import GWBasic.Proofs.Interactive.Format.Compare

/-! Division toward the upper endpoint. A number which ends below
exponent 148 skipped the loop entirely, leaving all but the comparison
budget available for the other direction. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

verify_pc L.scaleDown .. L.scaleDown_8

abbrev loopRegs : List XReg := .X30 :: .X16 :: mathRegs
def bias (power : Int) : Word := .ofInt 64 (128 + power)

variable {power : Int}

private theorem decrease (regs : Number p x s) (h : Normal p x.m)
    (val : s.get .X16 = bias power) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+23) pc%L.scaleDown s = segment g pc%L.upperTest t ∧
      Frame s t loopRegs ∧ Number p (x.divTen p) t ∧ t.get .X16 = bias (power+1) := by
  have link : Frame s (s.put .X30 pc%L.scaleDown_4) [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, enough, fr, next, run⟩ := Division.divide (regs.frame link) h (gas+2)
  have pc : CPU.returnPC (s.put .X30 pc%L.scaleDown_4) .X30 = pc%L.scaleDown_4 := by
    rw [CPU.returnPC, get_put, ite_eq_left rfl]; rfl
  obtain ⟨k, rfl⟩ := splitGas g 2
  rw [pc] at run
  rw [internal (step%L.scaleDown _), run]
  scan_segment L.scaleDown_4 .. L.scaleDown_8
  have step : Frame t (t.put .X16 (t.get .X16 + 1)) [.X16] := Frame.refl.put (by decide)
  refine ⟨_, _, by omega, rfl, ((link.weaken (by decide)).trans
    (fr.weaken (by decide))).trans (step.weaken (by decide)), next.frame step, ?_⟩
  rw [get_put, ite_eq_left rfl, fr.reg _ (by decide), link.reg _ (by decide), val,
    bias, bias, ← Int.add_assoc, BitVec.ofInt_add (128+power) 1]
  rfl

theorem down (fuel k : Nat) (regs : Number p x s) (test : Endpoint (upper p) s)
    (val : s.get .X16 = bias power) (h : Normal p x.m) (pos : 0 < x.e) (bound : x.e ≤ 255)
    (small : k ≤ fuel) (enough : x.e ≤ 151 + 3*(k : Int))
    (budget : reserve + 28*k + 5 ≤ gas) :
    let (y, a) := scaleDown p (upper p) fuel x power
    ∃ g t, reserve ≤ g ∧ segment gas pc%L.upperTest s = segment g pc%L.upperDone t ∧ Frame s t loopRegs ∧
      Number p y t ∧ t.get .X16 = bias a ∧ Bounded p y ∧
      power ≤ a ∧ a ≤ power+k ∧ (y.e < 148 → x.e < 148 ∧ gas ≤ g+5) := by
  induction fuel generalizing k s x power gas with
  | _ =>
    obtain ⟨i, rfl⟩ := splitGas gas 5
    obtain ⟨g, u, spare, run, fr⟩ := upperTest regs test pos bound i
    have limits := limits p
    have count := (fr.reg .X16 (by decide)).trans val
    by_cases large : greater x (upper p) = true
    · rw [ite_eq_left large] at run
      have gt := above.mp large
      first
      | omega
      | rename_i fuel ih
        rw [scaleDown, ite_eq_left large]
        obtain ⟨j, rfl⟩ := splitGas g 23
        obtain ⟨l, v, left, step, fv, next, exp⟩ := decrease (regs.frame fr) h count j
        obtain ⟨norm, lo, hi⟩ := div_normal (x := x) h
        have prior : Frame s v loopRegs := (fr.weaken (by decide)).trans fv
        obtain ⟨q, t, room, done, ft, number, value, ok, bot, top, easy⟩ :=
          ih (k-1) next (test.frame prior) exp norm (by omega) (by omega) (by omega)
            (by omega) (gas := l) (by omega)
        exact ⟨q, t, room, run.trans (step.trans done), prior.trans ft, number, value, ok,
          by omega, by omega, by intro low; have := easy low; omega⟩
    · rw [ite_eq_right large] at run
      rw [scaleDown]
      try rw [ite_eq_right large]
      have le : ¬(x.e > (upper p).e ∨ x.e = (upper p).e ∧ x.m > (upper p).m) := mt above.mpr large
      exact ⟨g, u, by omega, run, fr.weaken (by decide), regs.frame fr, count,
        ⟨h, pos, by omega, by omega⟩, by omega, by omega, by omega⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
