import GWBasic.Proofs.Interactive.Addition.Bounds

/-! An unsigned 64×64 product fits in 128 bits. The normalized fractions
have a product in [1/4, 1), so a single shift suffices. -/

namespace GWBasic.Proofs.Interactive.Entry.Arithmetic.Multiply

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF Spec.MBF.Product Packed

variable {s t : CPU.State} {p : Precision} {gas n m e : Nat} {neg other : Bool} {x y : Magnitude}

theorem highProduct_toNat (a b : Word) :
    (CPU.highProduct a b).toNat = a.toNat*b.toNat/2^64 := by
  have hi : a.toNat*b.toNat < 2^64 * 2^64 := Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
  change a.toNat*b.toNat < 2^128 at hi
  simp only [CPU.highProduct, BitVec.unsigned, ← Int.natCast_mul, BitVec.ofInt_natCast]
  change ((a.toNat * b.toNat % 2^128) >>> 64) % 2^64 = _
  rw [Nat.mod_eq_of_lt hi, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

theorem upper (a : Storable p x) (b : Storable p y) :
    x.m*y.m < 2^(p.width+8)*2^(p.width+8) :=
  Nat.mul_lt_mul_of_lt_of_lt (limits a).2.2 (limits b).2.2

theorem range (a : Storable p x) (b : Storable p y) :
    let high := x.m*y.m / 2^(p.width+8)
    high = 0 ∨ 2^(p.width+6) ≤ high ∧ high < 2^(p.width+8) := by
  have top := upper a b
  rcases a with rfl | ⟨na,_⟩
  · simp
  rcases b with rfl | ⟨nb,_⟩
  · simp
  have low := Nat.mul_le_mul na.1 nb.1
  cases p <;> simp [Precision.width] at low top ⊢ <;> omega

theorem guardNormal (h : Normal p m) : Normal p (guardBits m) := by
  unfold guardBits
  dsimp only
  cases p <;> simp [Normal,Precision.width] at h ⊢ <;> split <;> omega

end GWBasic.Proofs.Interactive.Entry.Arithmetic.Multiply

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Arithmetic.Multiply
export GWBasic.Proofs.Interactive.Entry.Arithmetic.Multiply (highProduct_toNat upper range guardNormal)
end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Arithmetic.Multiply
