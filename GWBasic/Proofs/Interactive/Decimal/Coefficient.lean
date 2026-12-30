import GWBasic.Proofs.Text.Shared

/-! The two-limb decimal accumulator. Beyond the MBF exponent range
the exact high bits no longer matter. The high bit of X21 must stay
set even if the next multiplication would wrap. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Decimal

open GWBasic.AArch64

def Coefficient (lo hi : Word) (n : Nat) : Prop :=
  min (hi.toNat * 2^64 + lo.toNat) (2^127) = min n (2^127)

theorem Coefficient.zero : Coefficient 0 0 0 := by unfold Coefficient; decide +kernel

/-- Compute the carry out of X17 with only 64-bit operations. -/
def carry (lo d : Word) : Word :=
  let base : Word := 4294967296
  let q := lo / base
  let r := lo - q * base
  (q * 10 + (r * 10 + d) / base) / base

def high (lo hi d : Word) : Word := hi * 10 + carry lo d

def save (lo hi d : Word) : Word :=
  if high lo hi d / 10 = hi then high lo hi d else 9223372036854775808

theorem carry_spec {lo d : Word} (digit : d.toNat < 10) :
    (carry lo d).toNat = (lo.toNat * 10 + d.toNat) / 2^64 := by
  have bound := lo.isLt
  have quotient : (lo / 4294967296).toNat = lo.toNat / 2^32 := BitVec.toNat_udiv
  have remainder : (lo - lo / 4294967296 * 4294967296).toNat = lo.toNat % 2^32 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, quotient]
    change (2^64 - (lo.toNat / 2^32 * 2^32) % 2^64 + lo.toNat) % 2^64 = _
    omega
  unfold carry
  dsimp only
  rw [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_mul, quotient,
    BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_mul, remainder]
  change ((lo.toNat / 2^32 * 10 % 2^64 +
    (lo.toNat % 2^32 * 10 % 2^64 + d.toNat) % 2^64 / 2^32) % 2^64) / 2^32 = _
  clear quotient remainder
  have q : lo.toNat / 2^32 * 10 < 2^64 := by omega
  have r : lo.toNat % 2^32 * 10 < 2^64 := by omega
  have rd : lo.toNat % 2^32 * 10 + d.toNat < 2^64 := by omega
  have sum : lo.toNat / 2^32 * 10 + (lo.toNat % 2^32 * 10 + d.toNat) / 2^32 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt q, Nat.mod_eq_of_lt r, Nat.mod_eq_of_lt rd, Nat.mod_eq_of_lt sum]
  omega

theorem high_spec {lo hi d : Word} (digit : d.toNat < 10) :
    (high lo hi d).toNat =
      (hi.toNat * 10 + (lo.toNat * 10 + d.toNat) / 2^64) % 2^64 := by
  rw [high, BitVec.toNat_add, BitVec.toNat_mul, carry_spec digit, Nat.mod_add_mod]
  rfl

private theorem no_wrap {h c : Nat} (small : c < 10) :
    (h*10+c)%2^64 / 10 = h ↔ h*10+c < 2^64 := by
  constructor
  · intro fits
    by_cases large : 2^64 ≤ h*10+c
    · rw [Nat.mod_eq_sub_mod large] at fits
      have := Nat.mod_le (h*10+c-2^64) (2^64)
      omega
    · omega
  · intro fits
    rw [Nat.mod_eq_of_lt fits]
    omega

private theorem next_min {a n : Nat} (h : min a (2^127) = min n (2^127)) (d : Nat) :
    min (a * 10 + d) (2^127) = min (n * 10 + d) (2^127) := by omega

private theorem limbs (lo hi d : Nat) :
    (hi*10+(lo*10+d)/2^64) * 2^64 + (lo*10+d)%2^64 = (hi*2^64+lo)*10+d := by omega

private theorem too_large (q r : Nat) (hq : 2^63 ≤ q) :
    min (q * 2^64 + r) (2^127) = 2^127 := by omega

theorem Coefficient.step {lo hi d : Word} {n : Nat}
    (h : Coefficient lo hi n) (digit : d.toNat < 10) :
    Coefficient (lo * 10 + d) (save lo hi d) (n * 10 + d.toNat) := by
  have bound := lo.isLt
  have small : (lo.toNat * 10 + d.toNat) / 2^64 < 10 := by omega
  have fits : high lo hi d / 10 = hi ↔
      hi.toNat * 10 + (lo.toNat * 10 + d.toNat) / 2^64 < 2^64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_udiv, high_spec digit]
    exact no_wrap small
  unfold Coefficient at *
  rw [← next_min h, ← limbs, BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_add_mod]
  unfold save
  split
  · rename_i ok
    rw [high_spec digit, Nat.mod_eq_of_lt (fits.mp ok)]
    rfl
  · rename_i over
    have big := Nat.le_of_not_gt (mt fits.mpr over)
    have le : 2^63 ≤ 2^64 := by decide
    rw [too_large _ _ (Nat.le_trans le big)]
    exact too_large _ _ (by decide +kernel)

end Decimal
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
