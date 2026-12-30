import GWBasic.Proofs.Interactive.Format.Interval

/-! The shared absolute-value rounding routine for display and CINT. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

verify_pc L.nearest .. L.nearestRound_8

abbrev shiftRegs : List XReg := [.X17,.X20]
abbrev nearestRegs : List XReg := [.X0,.X17,.X20]

private theorem shift (n e : Nat) (exp : (s.get .X14).toNat = e)
    (lim : (s.get .X20).toNat = e+n) (two : s.get .X0 = 2) (gas : Nat) :
    ∃ t, segment (gas+5*n+2) pc%L.shiftToUnits s = segment gas pc%L.nearestRound t ∧
      Frame s t shiftRegs ∧ (t.get .X17).toNat = (s.get .X17).toNat / 2^n := by
  induction n generalizing s with
  | zero =>
    scan_segment L.shiftToUnits .. L.shiftToUnits_4
    rw [ite_eq_left (by simp [compared_ge, BitVec.le_def, lim, exp])]
    exact ⟨_, rfl, Frame.refl.cmp, by simp [get_compared]⟩
  | succ n ih =>
    have step : ∃ t, segment (gas+5*(n+1)+2) pc%L.shiftToUnits s = segment (gas+5*n+2) pc%L.shiftToUnits t ∧
        Frame s t shiftRegs ∧ (t.get .X17).toNat = (s.get .X17).toNat/2 ∧
        (t.get .X20).toNat = e+n := by
      rw [show gas+5*(n+1)+2 = gas+5*n+2+5 by omega]
      scan_segment L.shiftToUnits .. L.shiftToUnits_4
      rw [ite_eq_right (by simp [compared_ge, BitVec.le_def, lim, exp])]
      scan_segment L.shiftToUnits_8 .. L.shiftToUnits_16
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · keep_registers
      · simp [get_put, get_compared, two, BitVec.toNat_udiv]
      · have lt := (s.get .X20).isLt
        simp [get_put, get_compared, BitVec.toNat_sub, lim]
        omega
    obtain ⟨u, run, fr, mag, dec⟩ := step
    obtain ⟨t, done, ft, val⟩ := ih (s := u) (by rw [fr.reg _ (by decide), exp]) dec
      ((fr.reg _ (by decide)).trans two)
    refine ⟨t, run.trans done, fr.trans ft, ?_⟩
    rw [val, mag, Nat.div_div_eq_div_mul, Nat.pow_succ']

private theorem prepare (code : s.get .X15 = widthCode p) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+5) pc%L.nearest s = segment g pc%L.shiftToUnits t ∧
      Frame s t [.X0,.X20] ∧ (t.get .X20).toNat = 128 + p.width + 7 ∧ t.get .X0 = 2 := by
  scan_segment L.nearest .. L.nearest_8
  cases p with
  | single =>
    rw [ite_eq_right (by simp [compared_eq, get_put, code, widthCode])]
    scan_segment L.nearest_12 .. L.nearestShift
    refine ⟨_, _, Nat.le_refl _, rfl, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [get_put, Precision.width]
  | double =>
    rw [ite_eq_left (by simp [compared_eq, get_put, code, widthCode]), internal (step%L.nearestShift _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [get_put, get_compared, Precision.width]

theorem exponent_nat (regs : Number p x s) (lo : 0 ≤ x.e) (hi : x.e ≤ 255) :
    (s.get .X14).toNat = x.e.toNat := by
  rw [regs.exponent, ← Int.toNat_of_nonneg lo, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  omega

theorem nearestCore (p : Precision) (exp : (s.get .X14).toNat = x.e.toNat)
    (mag : (s.get .X17).toNat = x.m) (two : s.get .X0 = 2)
    (lim : (s.get .X20).toNat = 128 + p.width + 7)
    (lo : 0 ≤ x.e) (hi : x.e ≤ 128 + (p.width : Int)) (k : Nat) :
    ∃ t, segment (k+3+5*shifts p x+2) pc%L.shiftToUnits s = segment k (CPU.returnPC s .X30) t ∧
      Frame s t shiftRegs ∧ (t.get .X17).toNat = x.nearest p := by
  obtain ⟨v, part, fv, value⟩ := shift (shifts p x) _ exp (by unfold shifts; omega) two (k+3)
  rw [mag] at value
  have d : 2 ≤ 2^shifts p x := by
    have pos : 1 ≤ shifts p x := by unfold shifts; omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) pos
  have small : x.m / 2^shifts p x ≤ x.m / 2 := Nat.div_le_div_left d (by decide)
  have lt := (s.get .X17).isLt
  rw [mag] at lt
  have add : ((v.get .X17) + 1).toNat = x.m / 2^shifts p x + 1 := by
    rw [BitVec.toNat_add, value, Nat.mod_eq_of_lt (by simp; omega)]; rfl
  rw [part]
  scan_segment L.nearestRound .. L.nearestRound_8
  simp only [CPU.returnPC, get_put, show XReg.X17 ≠ .X30 by decide, show XReg.X17 ≠ .X0 by decide,
    ite_true, ite_false, fv.reg .X30 (by decide)]
  refine ⟨_, rfl, (fv.put (by decide)).put (by decide), ?_⟩
  simp only [get_put, ite_true, fv.reg .X0 (by decide), two, BitVec.toNat_udiv, add, nearest_eq hi]
  rfl

theorem nearest (regs : Number p x s) (lo : 0 ≤ x.e) (hi : x.e ≤ 128 + (p.width : Int))
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+5*shifts p x+10) pc%L.nearest s = segment g (CPU.returnPC s .X30) t ∧
      Frame s t nearestRegs ∧ (t.get .X17).toNat = x.nearest p := by
  rw [show gas+5*shifts p x+10 = gas+3+5*shifts p x+2+5 by omega]
  obtain ⟨g, u, fuel, run, fr, lim, two⟩ := prepare regs.code (gas+3+5*shifts p x+2)
  obtain ⟨k, rfl⟩ : ∃ k, g = k+3+5*shifts p x+2 := ⟨g-(5*shifts p x+5), by omega⟩
  have bound : x.e ≤ 255 := by cases p <;> simp [Precision.width] at hi <;> omega
  have exp := exponent_nat (regs.frame fr) lo bound
  obtain ⟨t, done, ft, val⟩ := nearestCore p exp (regs.frame fr).mantissa two lim lo hi k
  rw [fr.ret] at done
  exact ⟨k, t, by omega, run.trans done, (fr.weaken (by decide)).trans (ft.weaken (by decide)), val⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
