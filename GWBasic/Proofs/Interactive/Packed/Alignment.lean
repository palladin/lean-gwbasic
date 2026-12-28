import GWBasic.Proofs.Interactive.Packed.Format

/-! Initial alignment of an unsigned integer. The machine shifts its
most significant one to the left edge of a 64- or 128-bit register
pair, then retains just the 24 or 56 bits required by the format. -/

namespace GWBasic.Proofs.Interactive.Entry.Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
variable {s t : CPU.State} {prec : Precision} {x : Magnitude}

open Spec.MBF (fromNat)

namespace Normalize

def count (n width : Nat) := width - (n.log2+1)
def exponent (n : Nat) := 128 + (n.log2+1)
def aligned (n width : Nat) := n * 2^count n width

def Top (n width : Nat) : Prop := 2^(width-1) ≤ n ∧ n < 2^width

variable {n width p : Nat}

theorem size (nz : n ≠ 0) (fits : n < 2^width) : n.log2+1 ≤ width :=
  (Nat.log2_lt nz).mpr fits

theorem top (nz : n ≠ 0) (fits : n < 2^width) : Top (aligned n width) width := by
  have bound := size nz fits
  have lo := Nat.mul_le_mul_right (2^count n width) (Nat.log2_self_le nz)
  have hi := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n))
    (Nat.pow_pos (a := 2) (n := count n width) (by decide))
  rw [← Nat.pow_add, show n.log2 + count n width = width-1 by unfold count; omega] at lo
  rw [← Nat.pow_add, show n.log2+1 + count n width = width by unfold count; omega] at hi
  exact ⟨lo, hi⟩

private theorem truncate (nz : n ≠ 0) (fits : n < 2^width) (le : p ≤ width) :
    aligned n width / 2^(width-p) =
      (n <<< (p-(n.log2+1))) >>> ((n.log2+1)-p) := by
  have bound := size nz fits
  rw [aligned, count, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  by_cases small : n.log2+1 ≤ p
  · rw [show width-(n.log2+1) = p-(n.log2+1)+(width-p) by omega, Nat.pow_add,
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),
      Nat.sub_eq_zero_of_le small, Nat.pow_zero, Nat.div_one]
  · rw [show width-p = (n.log2+1-p)+(width-(n.log2+1)) by omega, Nat.pow_add,
      Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide)),
      Nat.sub_eq_zero_of_le (by omega : p ≤ n.log2+1), Nat.pow_zero, Nat.mul_one]

theorem fromNat_spec (prec : Precision) (nz : n ≠ 0) (fits : n < 2^width)
    (le : prec.width ≤ width) :
    fromNat prec n =
      ⟨aligned n width / 2^(width-prec.width) * 256, (exponent n : Int)⟩ := by
  rw [truncate nz fits le]
  simp [fromNat, nz, exponent]

theorem normal (prec : Precision) (nz : n ≠ 0) (fits : n < 2^128) :
    Normal prec (fromNat prec n).m := by
  rw [fromNat_spec prec nz fits (by cases prec <;> decide)]
  have lt := top nz fits
  cases prec <;> simp [Top, Normal, Precision.width] at lt ⊢ <;> omega

theorem magnitude64 (prec : Precision) {m : Nat} (high : Top m 64) :
    m / 2^(64-prec.width) * 256 < 2^64 := by
  cases prec <;> simp [Top, Precision.width] at high ⊢ <;> omega

theorem top64 (high : Top n 128) : Top (n / 2^64) 64 := by
  unfold Top at *; omega

theorem divide64 (prec : Precision) (n : Nat) :
    n / 2^64 / 2^(64-prec.width) = n / 2^(128-prec.width) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  cases prec <;> rfl

theorem ofNat_succ (n : Nat) :
    BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _

theorem shift_double (n k : Nat) : (n+n) * 2^k = n * 2^(k+1) := by
  rw [Nat.pow_succ, Nat.add_mul, ← Nat.mul_assoc]; omega

theorem below {k : Nat} (high : Top (n * 2^(k+1)) width) :
    n+n < 2^width := by
  have le : 2 ≤ 2^(k+1) := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left 1 k)
  have := Nat.mul_le_mul_left n le
  have := high.2
  omega

end Normalize
end GWBasic.Proofs.Interactive.Entry.Packed
