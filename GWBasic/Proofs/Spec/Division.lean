import GWBasic.Spec.Numeric.Division

/-! In the quoted divider the denominator is shifted until zero and
the partial quotient lives in a single register. The independent
specification instead counts bits. The two stopping rules agree for
a normalized MBF denominator. -/

namespace GWBasic.Proofs.Division

open Spec.MBF

theorem divisor_shifts {d : Nat} (p : Precision)
    (lo : 2^(p.width+7) ≤ d) (hi : d < 2^(p.width+8)) (i : Nat) :
    d / 2^i = 0 ↔ p.width + 8 ≤ i := by
  rw [Nat.div_eq_zero_iff, or_iff_right (Nat.ne_of_gt (Nat.pow_pos (by decide)))]
  constructor
  · intro h
    by_cases enough : p.width + 8 ≤ i
    · exact enough
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ p.width+7 by omega)
    omega
  · intro h
    exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) h)

/-- The next n quotient bits fit in the low n bits of the result. -/
theorem digits_range (n r d q : Nat) :
    q * 2^n ≤ divideDigits n r d q ∧ divideDigits n r d q < (q+1) * 2^n := by
  induction n generalizing r d q with
  | zero => simp [divideDigits]
  | succ n ih =>
    rw [divideDigits, Nat.pow_succ]
    split
    · have h := ih (r-d) (d/2) (2*q+1)
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm] at h ⊢
      omega
    · have h := ih r (d/2) (2*q)
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm] at h ⊢
      omega

/-- At least one of the first two bits is set. Consequently the result
fits its working word and normalization takes at most one left shift. -/
theorem quotient_range (p : Precision) {x y : Nat} (lo : 2^(p.width+7) ≤ x)
    (hi : y < 2^(p.width+8)) :
    let m := divideDigits (p.width+8) x y 0
    2^(p.width+6) ≤ m ∧ m < 2^(p.width+8) := by
  refine ⟨?_, by simpa using (digits_range (p.width+8) x y 0).2⟩
  rw [divideDigits]
  split
  · have h := (digits_range (p.width+7) (x-y) (y/2) 1).1
    rw [Nat.one_mul] at h
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h
  · have lt : x > y/2 := by rw [Nat.pow_succ] at hi; omega
    rw [divideDigits, ite_eq_left lt]
    simpa using (digits_range (p.width+6) (x-y/2) (y/2/2) 1).1

end GWBasic.Proofs.Division
