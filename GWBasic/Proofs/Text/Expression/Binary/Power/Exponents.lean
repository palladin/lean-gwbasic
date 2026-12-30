import GWBasic.Proofs.Text.Expression.Binary.Power.Bounds

/-! Quantitative exponent bounds for the integer and fractional parts of a real exponent. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec (Value Evaluation)
open Spec.Power
variable {x y : Binary} {a b i j n m : Nat}


theorem Fits.whole (factor : Fits a x) (acc : Fits b y) (n : Nat) :
    Fits (b+n*a) (whole x n y) := by
  induction n using Nat.strongRecOn generalizing a b x y with
  | ind n ih =>
    rw [Spec.Power.whole]
    split
    · rename_i h;subst n;simpa using acc
    · rename_i nonzero
      have dec : n/2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero nonzero) (by decide)
      split
      · rename_i odd
        have eq : n = n/2*2+1 := by omega
        have cost : b+a+n/2*(a+a) = b+n*a := by
          conv => rhs;rw [eq]
          rw [Nat.add_mul, Nat.mul_assoc, Nat.two_mul, Nat.one_mul];omega
        rw [←cost]
        exact ih _ dec (factor.product factor) (acc.product factor)
      · rename_i even
        have eq : n = n/2*2 := by omega
        have cost : b+n/2*(a+a) = b+n*a := by
          conv => rhs;rw [eq]
          rw [Nat.mul_assoc, Nat.two_mul]
        rw [←cost]
        exact ih _ dec (factor.product factor) acc

theorem Fits.fraction (factor : Fits a x) (acc : Fits b y) (bits i : Nat) :
    Fits (b+i*a) (fraction bits i x y) := by
  induction i generalizing b x y with
  | zero => simpa [Spec.Power.fraction] using acc
  | succ i ih =>
    rw [Spec.Power.fraction]
    dsimp only
    rw [Nat.succ_mul, show b+(i*a+a) = b+a+i*a by omega]
    apply ih factor.root
    split
    · exact acc.product factor.root
    · exact acc.mono (by omega)

theorem one : Fits 1 ⟨2^63,0⟩ :=
  ⟨⟨by decide,by decide⟩,by decide,by decide⟩

theorem complete (factor : Fits 128 x) (n bits : Nat) (bounded : n ≤ 2^32) :
    let acc := whole x n ⟨2^63,0⟩
    Fits (2^40) (if bits = 0 then acc else fraction bits 32 x acc) := by
  have int := factor.whole one n
  dsimp only
  split
  · exact int.mono (by omega)
  · exact (factor.fraction int bits 32).mono (by omega)

end GWBasic.Proofs.Text.Expression.Binary.Power
