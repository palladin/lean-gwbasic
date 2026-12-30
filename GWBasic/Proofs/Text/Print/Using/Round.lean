import GWBasic.Spec.Numeric.Functions

/-! Rounding at a fixed decimal place. The machine only needs the last discarded digit, even when the divisor would not fit in a register. -/

namespace GWBasic.Proofs.Text.Print.Using

open Spec (Value)
open Spec.MBF (Precision magnitude precision zeros decimalDigits unpack)
variable {n k i j places width : Nat} {e : Int} {v : Value} {p : Precision}


def discard (n k : Nat) := (n + 10^k/2) / 10^k

def units (n : Nat) (shift : Int) :=
  let divisor := 10^(-shift).toNat
  (n * 10^shift.toNat + divisor/2) / divisor

theorem unitsZero (e : Int) : units 0 e = 0 := by
  simp only [units,Nat.zero_mul,Nat.zero_add]
  exact Nat.div_eq_of_lt (Nat.div_lt_self (Nat.pow_pos (by decide)) (by decide))

theorem unitsLeft (h : 0 ≤ e) : units n e = n * 10^e.toNat := by
  simp [units,show (-e).toNat = 0 by omega]

theorem unitsRight (h : e ≤ 0) : units n e = discard n (-e).toNat := by
  simp [units,discard,show e.toNat = 0 by omega]

theorem lastDigit (n : Nat) :
    discard n 1 = if n % 10 < 5 then n/10 else n/10+1 := by
  change (n+5)/10 = _
  split <;> omega

theorem dropDigit (n k : Nat) : discard n (k+2) = discard (n/10) (k+1) := by
  unfold discard
  rw [Nat.pow_succ _ (k+1),Nat.mul_comm (10^(k+1)) 10,←Nat.div_div_eq_div_mul]
  have eq : 10 * 10^(k+1) / 2 = 10 * (10^(k+1) / 2) := by rw [Nat.pow_succ];omega
  rw [eq,Nat.add_mul_div_left _ _ (by decide)]

theorem noRounding (n k : Nat) : discard (n * 10^k) k = n := by
  rw [discard,Nat.mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  rw [Nat.div_eq_of_lt (Nat.div_lt_self (Nat.pow_pos (by decide)) (by decide)),Nat.zero_add]

theorem cancelPlaces (n k places : Nat) : units (n * 10^k) (places - (k : Int)) = n * 10^places := by
  by_cases le : k ≤ places
  · rw [unitsLeft (by omega),Nat.mul_assoc,←Nat.pow_add,show k+((places : Int)-k).toNat = places by omega]
  rw [unitsRight (by omega)]
  have sum : places+(-((places : Int)-k)).toNat = k := by omega
  have eq := noRounding (n * 10^places) (-((places : Int)-k)).toNat
  rw [Nat.mul_assoc,←Nat.pow_add,sum] at eq
  exact eq

end GWBasic.Proofs.Text.Print.Using
