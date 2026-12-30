import GWBasic.Proofs.Interactive.Packed.Sticky

/-! The same multiply-by-ten routine supports both MBF widths. For a
single the high bit is tested against 2^32. For a double the word
itself wraps, so the comparison uses the original mantissa. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
variable {s t : CPU.State} {prec : Precision} {x : Magnitude}

namespace Multiply

private theorem remainder (w : Word) : (w-w/4*4).toNat = w.toNat % 4 := by
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv]
  change (2^64 - (w.toNat/4*4)%2^64 + w.toNat)%2^64 = _
  have := w.isLt
  omega

private theorem high (s : CPU.State) (gas : Nat) :
    ∃ t, Frame s t [.X0, .X14, .X20, .X21] ∧
      t.get .X14 = s.get .X14 + 3 ∧ t.get .X20 = s.get .X17 / 4 ∧
      (t.get .X21).toNat = (s.get .X17).toNat % 4 ∧ segment (gas+4) pc%L.multiplyTen s = segment gas pc%L.multiplyTen_16 t := by
  scan_segment L.multiplyTen .. L.multiplyTen_12
  refine ⟨_, ?_, ?_, ?_, ?_, rfl⟩
  · keep_registers
  all_goals simp only [get_put, ite_true, reduceCtorEq, ite_false, remainder]

private theorem add (s : CPU.State) (gas : Nat) :
    ∃ t, Frame s t [.X17, .X19, .X20, .X22] ∧ (t.get .X17).toNat =
      ((s.get .X17).toNat + (s.get .X20).toNat) % 2^64 ∧ t.get .X19 = s.get .X17 ∧
      t.get .X20 = 1 ∧ t.get .X22 = 0 ∧ segment (gas+4) pc%L.multiplyTen_16 s = segment gas pc%L.multiplyTen_32 t := by
  scan_segment L.multiplyTen_16 .. L.multiplyTen_28
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · keep_registers
  all_goals simp [get_put, BitVec.toNat_add]

structure Product (prec : Precision) (x : Magnitude) (s : CPU.State) : Prop where
  code : s.get .X15 = widthCode prec
  exponent : s.get .X14 = .ofInt 64 (x.e+3)
  mantissa : (s.get .X17).toNat = sum x.m % 2^64
  old : (s.get .X19).toNat = x.m
  one : s.get .X20 = 1
  rem : (s.get .X21).toNat = x.m % 4
  zero : s.get .X22 = 0

theorem product (regs : Number prec x s) (gas : Nat) :
    ∃ t, Frame s t mathRegs ∧ Product prec x t ∧ segment (gas+8) pc%L.multiplyTen s = segment gas pc%L.multiplyTen_32 t := by
  obtain ⟨a, fa, exp, q, rem, run⟩ := high s (gas+4)
  obtain ⟨t, ft, mag, old, one, zero, go⟩ := add a gas
  have fr : Frame s t mathRegs := (fa.weaken (by decide)).trans (ft.weaken (by decide))
  refine ⟨t, fr, ⟨(fr.reg _ (by decide)).trans regs.code, ?_, ?_, ?_, one, ?_, zero⟩, run.trans go⟩
  · rw [ft.reg _ (by decide), exp, regs.exponent, BitVec.ofInt_add]; rfl
  · rw [mag, q, fa.reg _ (by decide), regs.mantissa, BitVec.toNat_udiv, regs.mantissa]; rfl
  · rw [old, fa.reg _ (by decide), regs.mantissa]
  · rw [ft.reg _ (by decide), rem, regs.mantissa]

private theorem test_single (h : Product .single x s) (ok : Normal .single x.m) :
    s.get .X22 + (s.get .X20 <<< (32 : Nat)) ≤ s.get .X17 ↔ sum x.m ≥ 2^32 := by
  rw [h.zero, h.one, BitVec.le_def, h.mantissa]
  change 2^32 ≤ sum x.m % 2^64 ↔ _
  simp [Normal, Precision.width] at ok
  unfold sum; omega

private theorem test_double (h : Product .double x s) (ok : Normal .double x.m) :
    s.get .X19 ≤ s.get .X17 ↔ ¬sum x.m ≥ 2^64 := by
  rw [BitVec.le_def, h.old, h.mantissa]
  simp [Normal, Precision.width] at ok
  unfold sum; omega

private theorem branch (h : Product prec x s) (ok : Normal prec x.m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+6) pc%L.multiplyTen_32 s =
      segment g (if sum x.m ≥ 2^(prec.width+8) then pc%L.mulCarry else pc%L.sticky) t ∧
      Frame s t [.X19, .X22] ∧ (t.get .X22).toNat = sum x.m / 2^64 * 2^63 := by
  scan_segment L.multiplyTen_32 .. L.multiplyTen_36
  cases prec with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, h.code, widthCode])]
    scan_segment L.mulSingle .. L.mulSingle_8
    let a := (compared s .X15 4).put .X19 (s.get .X22 + (s.get .X20 <<< (32 : Nat)))
    let t := compared a .X17 (a.get .X19 <<< (0 : Nat))
    refine ⟨gas+1, t, by omega, ?_, (Frame.refl.cmp.put (by decide)).cmp, ?_⟩
    · simp only [t, a, get_compared, compared_ge, get_put, ite_true, reduceCtorEq, ite_false,
        BitVec.shiftLeft_zero, Bool.not_eq_true', decide_eq_false_iff_not, test_single h ok, ite_not]
      rfl
    · simp [t, a, get_compared, get_put, h.zero, sum]
      simp [Normal, Precision.width] at ok
      omega
  | double =>
    rw [ite_eq_right (by simp [compared_eq, h.code, widthCode])]
    scan_segment L.multiplyTen_40 .. L.multiplyTen_44
    simp only [compared_ge, get_compared, BitVec.shiftLeft_zero, decide_eq_true_eq,
      test_double h ok, ite_not]
    change ∃ g t, _ ∧ segment (gas+2) (if sum x.m ≥ 2^64 then pc%L.multiplyTen_48 else pc%L.sticky) _ =
      segment g (if sum x.m ≥ 2^64 then pc%L.mulCarry else pc%L.sticky) t ∧ _ ∧ _
    split
    · rename_i large
      scan_segment L.multiplyTen_48 .. L.multiplyTen_52
      refine ⟨gas, _, Nat.le_refl _, rfl, ?_, ?_⟩
      · keep_registers
      · simp [get_put, get_compared, h.zero, h.one]
        have := ok.fits
        unfold sum at *
        omega
    · rename_i small
      refine ⟨gas+2, _, by omega, rfl, Frame.refl.cmp.cmp, ?_⟩
      simp [get_compared, h.zero, Nat.div_eq_of_lt (Nat.lt_of_not_ge small)]

private theorem adjusted (code : Product prec x s) (ok : Normal prec x.m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+10) pc%L.multiplyTen_32 s = segment g pc%L.sticky t ∧
      Frame s t [.X0, .X14, .X17, .X19, .X22] ∧
      (t.get .X17).toNat = adjust prec x.m ∧ t.get .X14 = .ofInt 64 (x.e + delta prec x.m) ∧
      (t.get .X21).toNat = x.m % 4 := by
  obtain ⟨g, t, enough, run, fr, carry⟩ := branch code ok (gas+4)
  have old := (fr.reg .X14 (by decide)).trans code.exponent
  have mag : (t.get .X17).toNat = sum x.m % 2^64 := by
    rw [fr.reg _ (by decide), code.mantissa]
  have rem : (t.get .X21).toNat = x.m % 4 := by
    rw [fr.reg _ (by decide), code.rem]
  rw [run, adjust, delta]
  split
  · obtain ⟨k, rfl⟩ := splitGas g 4
    scan_segment L.mulCarry .. L.mulCarry_12
    refine ⟨k, _, by omega, rfl, ?_, ?_, ?_, ?_⟩
    · exact ((((fr.weaken (by decide)).put (by decide)).put (by decide)).put
        (by decide)).put (by decide)
    · simp only [get_put, ite_true, ite_false, reduceCtorEq, BitVec.shiftLeft_zero,
        BitVec.toNat_add, BitVec.toNat_udiv, mag, carry]
      change (sum x.m % 2^64 / 2 + sum x.m / 2^64 * 2^63) % 2^64 = sum x.m / 2
      have := ok.fits
      have bound : sum x.m < 2 * 2^64 := by unfold sum; omega
      generalize sum x.m = y at bound ⊢
      omega
    · simp only [get_put, ite_true, ite_false, reduceCtorEq, old]
      rw [show x.e + 4 = x.e + 3 + 1 by omega, BitVec.ofInt_add (x.e+3) 1]; rfl
    · simp [get_put, rem]
  · rename_i small
    refine ⟨g, t, by omega, rfl, fr.weaken (by decide), ?_, old, rem⟩
    rw [mag, Nat.mod_eq_of_lt]
    cases prec <;> simp [Precision.width] at small <;> omega

theorem multiply (regs : Number prec x s) (ok : Normal prec x.m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t mathRegs ∧ Number prec (x.timesTen prec) t ∧
      segment (gas+25) pc%L.multiplyTen s = segment g (CPU.returnPC s .X30) t := by
  obtain ⟨u, fu, code, run⟩ := product regs (gas+17)
  obtain ⟨g, t, enough, go, ft, mag, exp, rem⟩ := adjusted code ok (gas+7)
  obtain ⟨k, rfl⟩ := splitGas g 7
  have prior := fu.trans (ft.weaken (by decide))
  obtain ⟨g, v, left, done, fv, value⟩ := sticky t k
  have fr := prior.trans (fv.weaken (by decide))
  rw [prior.ret] at done
  refine ⟨g, v, by omega, fr, ⟨(fr.reg _ (by decide)).trans regs.code,
    (fv.reg _ (by decide)).trans exp, ?_⟩, run.trans (go.trans done)⟩
  have zero : t.get .X21 = 0 ↔ x.m % 4 = 0 := by rw [← BitVec.toNat_inj, rem]; rfl
  rw [value, mag]
  simp only [zero, Magnitude.timesTen, bne_iff_ne, ne_eq, ite_not, adjust, sum]
  split <;> rfl

end Multiply
end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
