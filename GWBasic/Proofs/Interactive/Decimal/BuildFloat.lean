import GWBasic.Proofs.Interactive.Decimal.PowerBounds

/-! Conversion from the integer coefficient and the adjusted
decimal power into a packed numeric token. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

decimal_images

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
open GWBasic.Proofs.Interactive.Entry.Packed (Number Normal Storable)

variable {w : Environment} {n i gas reserve : Nat} {xs out : List UInt8}
  {s t : CPU.State} {prec : Precision} {x : Magnitude}

open Spec.MBF (fromNat scale)
variable {num places k : Nat} {z : Int}

private theorem seed_zero (regs : Number prec ⟨0, 0⟩ s) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.scaleLiteral_20 s = exec g pc%L.applyPower t ∧
      Frame s t [.X0, .X17] ∧ Number prec (seed prec) t := by
  have zero : s.get .X17 = 0 := BitVec.toNat_inj.mp regs.mantissa
  scan_pc L.scaleLiteral_20 .. L.scaleLiteral_28
  cases prec with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, get_put, regs.code, widthCode]), more (step%L.zeroSingle _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [get_put, get_compared, regs.code, regs.exponent, zero, seed, Precision.width]
  | double =>
    rw [ite_eq_right (by simp [compared_eq, get_put, regs.code, widthCode])]
    scan_pc L.scaleLiteral_32 .. L.scaleLiteral_36
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [get_put, get_compared, regs.code, regs.exponent, zero, seed, Precision.width]

private theorem zero_start (sink : Sink w n i xs out prec s)
    (regs : Number prec ⟨0, 0⟩ s) (count : PowerCount z (s.get .X16) k)
    (fuel : reserve + 4 + allowance xs + 180 + 37 * min z.natAbs 86 ≤ gas) :
    Written w n out xs reserve (Spec.MBF.decimal prec 0 z) (exec gas pc%L.scaleLiteral_4 s) := by
  obtain ⟨l, rfl⟩ : ∃ l, gas = l+5+4 := ⟨gas-9, by omega⟩
  have zero : s.get .X14 = 0 := regs.exponent
  scan_pc L.scaleLiteral_4 .. L.scaleLiteral_8
  rw [ite_eq_right (by simp [compared_eq, zero])]
  scan_pc L.scaleLiteral_12 .. L.scaleLiteral_16
  let t := compared (compared s .X14 0) .X16 1025
  have fr : Frame s t [] := Frame.refl.cmp.cmp
  have cmp := count_positive count
  have off : (!t.ge) = true ↔ ¬ 0 < z := by
    change (!decide (1025 ≤ s.get .X16)) = true ↔ _
    rw [Bool.not_eq_true', decide_eq_false_iff_not, cmp]
  by_cases pos : 0 < z
  · rw [ite_eq_right (by exact fun h => off.mp h pos),
      zero_positive prec pos]
    obtain ⟨g, u, enough, run, fu, next⟩ := seed_zero (regs.frame fr) l
    rw [run]
    have power : PowerCount z (u.get .X16) k := by
      rw [fu.reg _ (by decide), fr.reg _ (by decide)]; exact count
    exact counted_scale ((sink.frame fr).frame fu) next (seed_normal prec)
      (Int.le_refl _) (by simp [seed]) (fun _ => pos) power (by omega)
  · rw [ite_eq_left (by exact off.mpr pos),
      zero_other prec pos]
    exact (sink.frame fr).store (regs.frame fr) (Or.inl rfl) rfl (by omega)

theorem normalized (sink : Sink w n i xs out prec s)
    (regs : Number prec (fromNat prec num) s) (fits : num < 2^128)
    (count : PowerCount z (s.get .X16) k)
    (fuel : reserve + 4 + allowance xs + 180 + 37 * min z.natAbs 86 ≤ gas) :
    Written w n out xs reserve (Spec.MBF.decimal prec num z) (exec gas pc%L.scaleLiteral_4 s) := by
  by_cases nz : num = 0
  · subst num; exact zero_start sink regs count fuel
  obtain ⟨l, rfl⟩ := splitGas gas 2
  have lower : 0 < (fromNat prec num).e := by simp [fromNat, nz]; omega
  have upper : (fromNat prec num).e ≤ 256 := by
    have := Packed.Normalize.size nz fits
    simp [fromNat, nz]; omega
  have ne : s.get .X14 ≠ 0#64 := by
    rw [Ne, ← BitVec.toNat_inj, exponent_nat regs (by omega) (by omega)]
    change ¬(fromNat prec num).e.toNat = 0
    omega
  have fr : Frame s (compared s .X14 0) [] := Frame.refl.cmp
  scan_pc L.scaleLiteral_4 .. L.scaleLiteral_8
  rw [ite_eq_left (by simp [compared_eq, ne]), nonzero_decimal prec nz]
  by_cases high : 255 < (fromNat prec num).e
  · rw [scale_stop _ _ _ (Or.inr high), finish_overflow _ high]
    exact range_high (sink.frame fr) (regs.frame fr) high (by omega) (by omega)
  · have hi := Int.le_of_not_gt high
    rw [← firstScale_eq _ _ _ lower hi]
    exact counted_scale (sink.frame fr) (regs.frame fr) (Packed.Normalize.normal prec nz fits)
      (by omega) hi (fun _ => by omega) count (by omega)

private theorem apply_normalize (sink : Sink w n i xs out prec s)
    (count : PowerCount z (s.get .X16) k)
    (fuel : reserve + 4 + allowance xs + 767 + 37 * min z.natAbs 86 ≤ gas) :
    Written w n out xs reserve (Spec.MBF.decimal prec (Packed.Normalize.limbs s) z) (exec gas pc%L.scaleLiteral s) := by
  obtain ⟨l, rfl⟩ : ∃ l, gas = l+586+1 := ⟨gas-587, by omega⟩
  let a := s.put .X30 pc%L.scaleLiteral_4
  have link : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, enough, fr, regs, run⟩ := Packed.Normalize.normalize (sink.frame link).code l
  have pc : CPU.returnPC a .X30 = pc%L.scaleLiteral_4 := by
    unfold a; rw [CPU.returnPC, get_put, ite_eq_left rfl]; rfl
  have same : Packed.Normalize.limbs a = Packed.Normalize.limbs s := by simp [a, Packed.Normalize.limbs, get_put]
  have final : PowerCount z (t.get .X16) k := by
    rw [fr.reg _ (by decide), link.reg _ (by decide)]
    exact count
  rw [same] at regs
  rw [pc] at run
  rw [more (step%L.scaleLiteral _), run]
  exact normalized ((sink.frame link).frame fr) regs (Packed.Normalize.limbs_bound s) final (by omega)

private theorem adjust_places (frac : s.get .X8 = .ofNat 64 places) (bound : places ≤ 256)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.buildFloat_12 s = exec g pc%L.scaleLiteral t ∧
      Frame s t [.X8, .X16] ∧ t.get .X16 = s.get .X16 - .ofNat 64 (places-1) := by
  scan_pc L.buildFloat_12 .. L.buildFloat_16
  cases places with
  | zero =>
    have zero : s.get .X8 = 0 := frac
    rw [ite_eq_left (by simp [compared_eq, zero])]
    refine ⟨_, _, by omega, rfl, Frame.refl.cmp, ?_⟩
    simp [get_compared]
  | succ k =>
    have nz : s.get .X8 ≠ 0#64 := by
      rw [frac]; exact mt (word_zero (by omega : k+1 < 2^64)).mp (Nat.succ_ne_zero _)
    rw [ite_eq_right (by simp [compared_eq, nz])]
    scan_pc L.buildFloat_20 .. L.buildFloat_24
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, frac, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem float_builder : FloatBuilder := by
  intro w n i xs out staged s gas reserve num z prec places h start coeff frac bound code power room fuel
  unfold conversionCost at fuel
  obtain ⟨l, rfl⟩ : ∃ l, gas = l+4+3 := ⟨gas-7, by omega⟩
  let a := ((reset s).put .X3 ((reset s).get .X23)).put .X23 0
  have fr : Frame s a [.X2, .X3, .X23] :=
    ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  have sink : Sink w n i xs out prec a := by
    have pos : (reset s).get .X23 = .ofNat 64 (stagingBase + out.length) := by
      simp [reset, get_put, start]
    refine ⟨(rewind h pos).put .X23 0, (fr.reg _ (by decide)).trans code, ?_, room⟩
    simp [a, get_put]
  obtain ⟨g, t, enough, run, ft, count⟩ := adjust_places ((fr.reg _ (by decide)).trans frac) bound l
  rw [fr.reg .X16 (by decide), power] at count
  obtain ⟨k, counts⟩ := power_count z (places-1) (by omega)
  rw [← count] at counts
  have same : Packed.Normalize.limbs t = Packed.Normalize.limbs s := by
    simp only [Packed.Normalize.limbs, ft.reg .X21 (by decide), ft.reg .X17 (by decide),
      fr.reg .X21 (by decide), fr.reg .X17 (by decide)]
  rw [same_decimal prec coeff, ← same]
  scan_pc L.buildFloat .. L.buildFloat_8
  change Written _ _ _ _ _ _ (exec (l+4) pc%L.buildFloat_12 a)
  rw [run]
  apply apply_normalize (sink.frame ft) counts
  split at fuel <;> omega

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
