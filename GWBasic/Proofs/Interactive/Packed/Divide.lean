import GWBasic.Proofs.Interactive.Packed.RoundChoice

/-! Division by ten. Splitting m-1 into quotient and remainder avoids
overflow in the specification's numerator 4*m-1. A remainder of
four is reduced to three before the fourfold quotient is added. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
variable {s t : CPU.State} {prec : Precision} {x : Magnitude}

theorem div_normal (ok : Normal prec x.m) :
    Normal prec (x.divTen prec).m ∧
      x.e - 4 ≤ (x.divTen prec).e ∧ (x.divTen prec).e ≤ x.e - 3 := by
  by_cases small : (4*x.m-1)/5 < 2^(prec.width + 7) <;>
    simp only [Magnitude.divTen, small, ite_true, ite_false] <;>
    cases prec <;> simp [Normal, Precision.width] at ok small ⊢ <;> omega

namespace Division

private theorem qr (m : Word) (nz : m.toNat ≠ 0) :
    let a := m-1
    let q := a/5
    let r := a-q*5
    let d := if r = 4 then (3 : Word) else r
    (d + (q <<< (2 : Nat))).toNat = (4*m.toNat-1)/5 := by
  have bound := m.isLt
  have sub : (m-1).toNat = m.toNat-1 := by
    rw [BitVec.toNat_sub]; change (2^64-1+m.toNat)%2^64 = _; omega
  have q : ((m-1)/5).toNat = (m.toNat-1)/5 := by rw [BitVec.toNat_udiv, sub]; rfl
  have r : (m-1-(m-1)/5*5).toNat = (m.toNat-1)%5 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, q, sub]
    change (2^64 - ((m.toNat-1)/5*5)%2^64 + (m.toNat-1)) % 2^64 = _
    omega
  have eq : m-1-(m-1)/5*5 = 4 ↔ (m.toNat-1)%5 = 4 := by rw [← BitVec.toNat_inj, r]; rfl
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, q]
  split
  · rename_i yes
    have := eq.mp yes
    change (3 + ((m.toNat-1)/5*4)%2^64)%2^64 = _
    omega
  · rename_i no
    have := mt eq.mpr no
    rw [r]
    have qfits : (m.toNat-1)/5 * 2^2 < 2^64 := by omega
    rw [Nat.mod_eq_of_lt qfits, Nat.mod_eq_of_lt (by omega)]
    have cases : (m.toNat-1)%5 = 0 ∨ (m.toNat-1)%5 = 1 ∨ (m.toNat-1)%5 = 2 ∨
        (m.toNat-1)%5 = 3 := by omega
    rcases cases with h | h | h | h <;> omega

private theorem first (s : CPU.State) (gas : Nat) :
    let q := (s.get .X17-1)/5
    let r := s.get .X17-1-q*5
    ∃ t, Frame s t [.X0, .X17, .X20] ∧ t.get .X17 = q ∧ t.get .X20 = r ∧
      segment (gas+4) pc%L.divideTen s = segment gas pc%L.divideTen_16 t := by
  scan_segment L.divideTen .. L.divideTen_12
  refine ⟨_, ?_, ?_, ?_, rfl⟩
  · keep_registers
  all_goals simp [get_put]

private theorem combine (s : CPU.State) (gas : Nat) :
    let d := if s.get .X20 = 4 then (3 : Word) else s.get .X20
    ∃ g t, gas ≤ g ∧ segment (gas+4) pc%L.divideTen_16 s = segment g pc%L.divRemainder_4 t ∧
      Frame s t [.X0, .X17, .X20] ∧ t.get .X17 = d + (s.get .X17 <<< (2 : Nat)) := by
  dsimp only
  scan_segment L.divideTen_16 .. L.divideTen_20
  by_cases eq : s.get .X20 = 4#64
  · rw [ite_eq_right (by simp [compared_eq, eq])]
    scan_segment L.divideTen_24 .. L.divRemainder
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, eq]
  · rw [ite_eq_left (by simp [compared_eq, eq]), internal (step%L.divRemainder _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, eq]

theorem quotient (regs : Number prec x s) (ok : Normal prec x.m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+8) pc%L.divideTen s = segment g pc%L.divRemainder_4 t ∧
      Frame s t [.X0, .X17, .X20] ∧ (t.get .X17).toNat = (4*x.m-1)/5 := by
  obtain ⟨u, fu, q, r, run⟩ := first s (gas+4)
  obtain ⟨g, t, enough, go, ft, mag⟩ := combine u gas
  refine ⟨g, t, enough, run.trans go, fu.trans ft, ?_⟩
  rw [mag, q, r, ← regs.mantissa]
  exact qr _ (by rw [regs.mantissa]; exact ok.nonzero)

private theorem threshold (code : s.get .X15 = widthCode prec) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+7) pc%L.divRemainder_4 s = segment g pc%L.divNormalize t ∧
      Frame s t [.X14, .X0, .X20] ∧ (t.get .X20).toNat = 2^(prec.width + 7) ∧
      t.get .X14 = s.get .X14 - 3 := by
  scan_segment L.divRemainder_4 .. L.divRemainder_20
  cases prec with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, get_put, code, widthCode]), internal (step%L.divSingle _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [get_put, get_compared, Precision.width]
  | double =>
    rw [ite_eq_right (by simp [compared_eq, get_put, code, widthCode])]
    scan_segment L.divRemainder_24 .. L.divRemainder_28
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [get_put, get_compared, Precision.width]

private theorem exponent_three (e : Int) :
    BitVec.ofInt 64 (e - 3) = BitVec.ofInt 64 e - 3 := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.sub_eq_add_neg]; rfl

private theorem exponent_four (e : Int) :
    BitVec.ofInt 64 (e - 4) = BitVec.ofInt 64 e - 3 - 1 := by
  rw [show e - 4 = e - 3 + (-1) by omega, BitVec.ofInt_add, exponent_three]
  simp only [BitVec.sub_eq_add_neg]; rfl

private theorem normalize (code : s.get .X15 = widthCode prec)
    (exp : s.get .X14 = BitVec.ofInt 64 x.e - 3)
    (limit : (s.get .X20).toNat = 2^(prec.width+7))
    (mag : (s.get .X17).toNat = (4*x.m-1)/5) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [.X14, .X17] ∧ Number prec (x.divTen prec) t ∧
      segment (gas+5) pc%L.divNormalize s = segment g (CPU.returnPC s .X30) t := by
  scan_segment L.divNormalize .. L.divNormalize_4
  have cmp : s.get .X20 ≤ s.get .X17 ↔ 2^(prec.width+7) ≤ (4*x.m-1)/5 := by
    rw [BitVec.le_def, limit, mag]
  unfold Magnitude.divTen
  dsimp only
  split
  · rename_i small
    have ne := mt cmp.mp (Nat.not_le.mpr small)
    rw [ite_eq_right (by simp [compared_ge, ne])]
    scan_segment L.divNormalize_8 .. L.divDone
    let u := compared s .X17 (s.get .X20 <<< (0 : Nat))
    let t := (u.put .X17 (u.get .X17 + (u.get .X17 <<< (0 : Nat)))).put .X14 (u.get .X14 - 1)
    have fr : Frame s t [.X14, .X17] := (Frame.refl.cmp.put (by decide)).put (by decide)
    refine ⟨gas, t, Nat.le_refl _, fr,
      ⟨(fr.reg _ (by decide)).trans code, ?_, ?_⟩, ?_⟩
    · simp [t, u, get_put, get_compared, exp, exponent_four]
    · simp [t, u, get_put, get_compared, BitVec.toNat_add, mag]
      cases prec <;> simp [Precision.width] at small <;> omega
    · rw [← fr.ret]
      simp [t, u, get_put, get_compared]
  · rename_i large
    have ge := cmp.mpr (Nat.le_of_not_gt large)
    rw [ite_eq_left (by simp [compared_ge, ge]), internal (step%L.divDone _)]
    exact ⟨gas+2, _, by omega, Frame.refl.cmp,
      ⟨code, exp.trans (exponent_three _).symm, mag⟩, rfl⟩

theorem divide (regs : Number prec x s) (ok : Normal prec x.m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t mathRegs ∧ Number prec (x.divTen prec) t ∧
      segment (gas+20) pc%L.divideTen s = segment g (CPU.returnPC s .X30) t := by
  obtain ⟨g, u, enough, run, fr, mag⟩ := quotient regs ok (gas+12)
  obtain ⟨k, rfl⟩ := splitGas g 7
  obtain ⟨g, t, spare, go, ft, limit, exp⟩ :=
    threshold ((fr.reg _ (by decide)).trans regs.code) k
  obtain ⟨l, rfl⟩ := splitGas g 5
  have prior : Frame s t mathRegs := (fr.weaken (by decide)).trans (ft.weaken (by decide))
  rw [fr.reg .X14 (by decide), regs.exponent] at exp
  obtain ⟨g, v, left, fv, value, last⟩ := normalize (x := x)
    ((prior.reg _ (by decide)).trans regs.code) exp limit
    (by rw [ft.reg _ (by decide), mag]) l
  rw [prior.ret] at last
  exact ⟨g, v, by omega, prior.trans (fv.weaken (by decide)), value, run.trans (go.trans last)⟩

end Division
end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
