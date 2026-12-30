import GWBasic.Proofs.Interactive.Decimal.ValTape

/-! The two paths to accumulateDigit. X5 counts all digits after
the first nonzero digit. X6 only advances on fractional zeroes. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

decimal_images

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

structure Registers (i : Nat) (out : List UInt8) (p : Part) (ds : List UInt8) (s : CPU.State) : Prop where
  start : s.get .X23 = .ofNat 64 (stagingBase + out.length)
  digits : s.get .X5 = .ofNat 64 (count p ds)
  zeros : s.get .X6 = .ofNat 64 (count p ds - significant p ds)
  point : s.get .X8 = .ofNat 64 (places p ds)
  value : Coefficient (s.get .X17) (s.get .X21) (coefficient (chars (raw p ds)))
  size : (raw p ds).length ≤ i

theorem widen_zero (b : UInt8) : CPU.widen b = 48 ↔ b = 48 :=
  byte_eq (v := 48)

theorem word_zero {n : Nat} (small : n < 2^64) : BitVec.ofNat 64 n = 0 ↔ n = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; rfl

theorem counter (s : CPU.State) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.significantDigit s = exec g pc%L.accumulateDigit t ∧ Frame s t [.X5] ∧
      t.get .X5 = if s.get .X5 = 0 ∧ s.get .X1 = 48 then 0 else s.get .X5 + 1 := by
  scan_pc L.significantDigit .. L.significantDigit_4
  by_cases empty : s.get .X5 = 0
  · rw [ite_eq_right (by simp [compared_eq, empty])]
    scan_pc L.significantDigit_8 .. L.significantDigit_12
    by_cases zero : s.get .X1 = 48
    · rw [ite_eq_left (by simp [compared_eq, get_compared, zero])]
      refine ⟨_, _, by omega, rfl, Frame.refl.cmp.cmp, ?_⟩
      simp [get_compared, empty, zero]
    · change s.get .X1 ≠ 48#64 at zero
      rw [ite_eq_right (by simp [compared_eq, get_compared, zero]), more (step%L.countDigit _)]
      refine ⟨_, _, by omega, rfl, Frame.refl.cmp.cmp.put (by decide), ?_⟩
      simp [get_put, get_compared, empty, zero]
  · change s.get .X5 ≠ 0#64 at empty
    rw [ite_eq_left (by simp [compared_eq, empty]), more (step%L.countDigit _)]
    refine ⟨_, _, by omega, rfl, Frame.refl.cmp.put (by decide), ?_⟩
    simp [get_put, get_compared, empty]

theorem counter_spec (val : s.get .X1 = CPU.widen b)
    (old : s.get .X5 = .ofNat 64 (count p ds)) (size : (raw p ds).length ≤ 255)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.significantDigit s = exec g pc%L.accumulateDigit t ∧ Frame s t [.X5] ∧
      t.get .X5 = .ofNat 64 (count p (ds ++ [b])) := by
  obtain ⟨g, t, enough, run, fr, eq⟩ := counter s gas
  have bound := count_le p ds
  refine ⟨g, t, enough, run, fr, ?_⟩
  have small : count p ds < 2^64 := by omega
  simp only [eq, old, val, count_snoc, word_zero small, widen_zero]
  split
  · rfl
  · rw [BitVec.ofNat_add]; rfl

theorem fraction_counter (val : s.get .X1 = CPU.widen b)
    (regs : Registers i out (some whole) ds s) (small : i ≤ 255)
    (gas : Nat) :
    let ds' := ds ++ [b]
    ∃ g t, gas ≤ g ∧ exec (gas+9) pc%L.fractionalDigit s = exec g pc%L.accumulateDigit t ∧ Frame s t [.X5, .X6, .X8] ∧
      t.get .X5 = .ofNat 64 (count (some whole) ds') ∧
      t.get .X6 = .ofNat 64 (count (some whole) ds' - significant (some whole) ds') ∧
      t.get .X8 = .ofNat 64 (places (some whole) ds') := by
  dsimp only
  have size := Nat.le_trans regs.size small
  have fits := Nat.le_trans (count_le _ _) size
  have sig := significant_le (some whole) ds
  have point : s.get .X8 + 1#64 = .ofNat 64 (places (some whole) (ds ++ [b])) := by
    rw [regs.point]
    simp only [places, Option.isSome_some, ite_true, List.length_append, List.length_singleton]
    simp only [BitVec.ofNat_add]
  scan_pc L.fractionalDigit .. L.fractionalDigit_8
  by_cases zero : b = 48
  · subst b
    rw [ite_eq_right (by simp [compared_eq, get_put, val]; rfl)]
    scan_pc L.fractionalDigit_12 .. L.fractionalDigit_16
    have test : s.get .X5 = 0 ↔ count (some whole) ds = 0 := by
      rw [regs.digits, word_zero (by omega)]
    by_cases empty : count (some whole) ds = 0
    · have eq := test.mpr empty
      rw [ite_eq_left (by simp [compared_eq, get_compared, get_put, eq])]
      refine ⟨_, _, by omega, rfl, ?_, ?_, ?_, ?_⟩
      · keep_registers
      all_goals simp [get_put, get_compared, eq, regs.zeros, significant_snoc, count_snoc,
        empty, point]
    · have ne : s.get .X5 ≠ 0#64 := mt test.mp empty
      rw [ite_eq_right (by simp [compared_eq, get_compared, get_put, ne])]
      scan_pc L.fractionalDigit_20 .. L.fractionalDigit_24
      rw [more (step%L.countDigit _)]
      refine ⟨_, _, by omega, rfl, ?_, ?_, ?_, ?_⟩
      · keep_registers
      · simp [get_put, get_compared, regs.digits, count_snoc, empty, BitVec.ofNat_add]
      · have diff : count (some whole) ds + 1 - significant (some whole) ds =
            count (some whole) ds - significant (some whole) ds + 1 := by omega
        simp [get_put, get_compared, regs.zeros, significant_snoc, count_snoc, empty, diff,
          BitVec.ofNat_add]
      · simp [get_put, get_compared, point]
  · have ne : CPU.widen b ≠ 48#64 := mt (widen_zero b).mp zero
    rw [ite_eq_left (by simp [compared_eq, get_put, val, ne]), more (step%L.resetTrailing _)]
    let t := (compared (s.put .X8 (s.get .X8 + 1)) .X1 48).put .X6 0
    have fr : Frame s t [.X8, .X6] := Frame.refl.put (by decide) |>.cmp |>.put (by decide)
    obtain ⟨g, u, enough, run, fu, eq⟩ :=
      counter_spec ((fr.reg .X1 (by decide)).trans val)
        ((fr.reg .X5 (by decide)).trans regs.digits) size gas
    refine ⟨g, u, enough, run, (fr.weaken (by decide)).trans (fu.weaken (by decide)), eq, ?_, ?_⟩
    · rw [fu.reg _ (by decide)]
      simp [t, get_put, significant_snoc, zero]
    · rw [fu.reg _ (by decide)]
      simp [t, get_put, get_compared, point]

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
