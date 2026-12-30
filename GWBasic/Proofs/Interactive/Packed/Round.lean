import GWBasic.Proofs.Interactive.Packed.RoundChoice

/-! Rounding overflow and carry into the exponent. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
variable {s t : CPU.State} {prec : Precision} {x : Magnitude}

namespace Rounding

theorem rounded_spec (x : Magnitude) (prec : Precision) (even : Bool) :
    let n := x.m / 256 + if up even x.m then 1 else 0
    x.rounded prec even =
      if n ≥ 2^prec.width then ⟨n*128, x.e+1⟩ else ⟨n*256, x.e⟩ := rfl

theorem rounded_normal (ok : Normal prec x.m) (even : Bool) :
    Normal prec (x.rounded prec even).m ∧
      x.e ≤ (x.rounded prec even).e ∧ (x.rounded prec even).e ≤ x.e + 1 := by
  rw [rounded_spec]
  cases prec <;> cases up even x.m <;>
    simp [Normal, Precision.width] at ok ⊢ <;> split <;> simp <;> omega

private theorem increment (code : s.get .X15 = widthCode prec)
    (bound : (s.get .X20).toNat < 2^prec.width) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+7) pc%L.roundIncrement s = segment g pc%L.roundLimit t ∧
      Frame s t [.X19, .X20, .X21] ∧ (t.get .X20).toNat = (s.get .X20).toNat + 1 ∧
      (t.get .X19).toNat = 2^prec.width := by
  have fits : (s.get .X20).toNat + 1 < 2^64 := by
    cases prec <;> simp [Precision.width] at bound <;> omega
  scan_segment L.roundIncrement .. L.roundIncrement_16
  cases prec with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, get_put, code, widthCode]), internal (step%L.roundSingle _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
    · simp [get_put, get_compared, Precision.width]
  | double =>
    rw [ite_eq_right (by simp [compared_eq, get_put, code, widthCode])]
    scan_segment L.roundIncrement_20 .. L.roundIncrement_24
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
    · simp [get_put, get_compared, Precision.width]

private theorem carry (limit : (s.get .X19).toNat = 2^prec.width)
    (bound : (s.get .X20).toNat ≤ 2^prec.width) (gas : Nat) :
    let n := (s.get .X20).toNat
    ∃ g t, gas ≤ g ∧ segment (gas+5) pc%L.roundLimit s = segment g pc%L.roundReady t ∧
      Frame s t [.X14, .X20, .X21] ∧
      (t.get .X20).toNat = (if n ≥ 2^prec.width then n/2 else n) ∧
      t.get .X14 = if n ≥ 2^prec.width then s.get .X14 + 1 else s.get .X14 := by
  dsimp only
  scan_segment L.roundLimit .. L.roundLimit_4
  by_cases overflow : (s.get .X20).toNat ≥ 2^prec.width
  · have eq : s.get .X20 = s.get .X19 := BitVec.toNat_inj.mp (by omega)
    rw [ite_eq_right (by simp [compared_eq, eq])]
    scan_segment L.roundLimit_8 .. L.roundLimit_16
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · rw [ite_eq_left overflow]
      simp only [get_put, get_compared, ite_true, ite_false, reduceCtorEq, BitVec.toNat_udiv]; rfl
    · rw [ite_eq_left overflow]; simp [get_put, get_compared]
  · have ne : s.get .X20 ≠ s.get .X19 := by rw [Ne, ← BitVec.toNat_inj]; omega
    rw [ite_eq_left (by simp [compared_eq, ne])]
    exact ⟨gas+3, _, by omega, rfl, Frame.refl.cmp, (ite_eq_right overflow).symm,
      (ite_eq_right overflow).symm⟩

private theorem increase (code : s.get .X15 = widthCode prec)
    (mantissa : (s.get .X20).toNat = x.m / 256) (exp : s.get .X14 = .ofInt 64 x.e)
    (ok : Normal prec x.m) {even : Bool} (inc : up even x.m = true) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+12) pc%L.roundIncrement s = segment g pc%L.roundReady t ∧
      Frame s t [.X14, .X19, .X20, .X21] ∧
      (t.get .X20).toNat * 256 = (x.rounded prec even).m ∧
      t.get .X14 = .ofInt 64 (x.rounded prec even).e := by
  have bound : (s.get .X20).toNat < 2^prec.width := by
    cases prec <;> simp [Normal, Precision.width] at ok ⊢ <;> omega
  obtain ⟨g, t, enough, run, fr, next, limit⟩ := increment code bound (gas+5)
  obtain ⟨k, rfl⟩ := splitGas g 5
  obtain ⟨l, u, spare, go, fu, mant, expo⟩ := carry limit (by omega) k
  rw [rounded_spec, inc]
  simp only [ite_true, mantissa] at next ⊢
  refine ⟨l, u, by omega, run.trans go,
    (fr.weaken (by decide)).trans (fu.weaken (by decide)), ?_, ?_⟩
  · rw [mant, next]
    split
    · cases prec <;> simp [Precision.width] at * <;> omega
    · rfl
  · rw [expo, fr.reg .X14 (by decide), exp, next]
    split
    · rw [BitVec.ofInt_add]; rfl
    · rfl

theorem roundAll (regs : Number prec x s) (ok : Normal prec x.m ∨ x = ⟨0, 0⟩)
    (even : Bool) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t mathRegs ∧ Number prec (x.rounded prec even) t ∧
      segment (gas+28) (entry even) s = segment g (CPU.returnPC s .X30) t := by
  obtain ⟨a, v, fuel, run, fv, base, mode, n, rem⟩ := prepare even s (gas+23)
  rw [regs.mantissa] at n rem
  obtain ⟨k, rfl⟩ := splitGas a 9
  obtain ⟨g, u, spare, go, fu⟩ := choose mode n rem k
  have prior : Frame s u workRegs := fv.trans (fu.weaken (by decide))
  have whole : (u.get .X20).toNat = x.m / 256 := by rw [fu.reg _ (by decide), n]
  have code := (prior.reg .X15 (by decide)).trans regs.code
  have exp := (prior.reg .X14 (by decide)).trans regs.exponent
  have ready : ∃ l t, gas+2 ≤ l ∧
      segment g (if up even x.m then pc%L.roundIncrement else pc%L.roundReady) u = segment l pc%L.roundReady t ∧
      Frame u t [.X14, .X19, .X20, .X21] ∧
      (t.get .X20).toNat * 256 = (x.rounded prec even).m ∧
      t.get .X14 = .ofInt 64 (x.rounded prec even).e := by
    split
    · rename_i yes
      obtain ⟨j, rfl⟩ := splitGas g 12
      have normal : Normal prec x.m := ok.resolve_right (by
        intro eq
        rw [eq] at yes
        simp [up] at yes)
      obtain ⟨l, t, enough, step, ft, mag, expo⟩ := increase code whole exp normal yes j
      exact ⟨l, t, by omega, step, ft, mag, expo⟩
    · rename_i no
      have small : ¬x.m/256 ≥ 2^prec.width := by
        rcases ok with ok | rfl
        · cases prec <;> simp [Normal, Precision.width] at ok ⊢ <;> omega
        · cases prec <;> decide
      refine ⟨g, u, by omega, rfl, Frame.refl, ?_, ?_⟩
      all_goals simp only [rounded_spec, no, Bool.false_eq_true, ite_false, Nat.add_zero, small, whole, exp]
  obtain ⟨l, t, enough, step, ft, mag, expo⟩ := ready
  obtain ⟨j, rfl⟩ := splitGas l 2
  have same : Frame s t mathRegs :=
    (prior.weaken (by decide)).trans (ft.weaken (by decide))
  have radix : t.get .X0 = 256 :=
    (ft.reg _ (by decide)).trans ((fu.reg _ (by decide)).trans base)
  rw [run, go, step]
  scan_segment L.roundReady .. L.roundReady_4
  let r := t.put .X17 (t.get .X20 * t.get .X0)
  have fr : Frame s r mathRegs := same.put (by decide)
  refine ⟨j, r, by omega, fr, ⟨(fr.reg _ (by decide)).trans regs.code, ?_, ?_⟩, ?_⟩
  · simp [r, get_put, expo]
  · rw [show r = t.put _ _ from rfl, get_put, ite_eq_left rfl, BitVec.toNat_mul, radix]
    change (t.get .X20).toNat * 256 % 2^64 = _
    rw [mag, Nat.mod_eq_of_lt]
    rcases ok with ok | rfl
    · exact (rounded_normal ok even).1.fits
    · cases prec <;> cases even <;> decide
  · rw [← fr.ret]

theorem round (regs : Number prec x s) (ok : Normal prec x.m) (even : Bool) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t mathRegs ∧ Number prec (x.rounded prec even) t ∧
      segment (gas+28) (entry even) s = segment g (CPU.returnPC s .X30) t :=
  roundAll regs (.inl ok) even gas

end Rounding
end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
