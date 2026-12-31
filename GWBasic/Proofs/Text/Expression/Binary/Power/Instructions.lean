import GWBasic.Spec.Numeric.Functions
import GWBasic.Proofs.Text.Expression.Path

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec.Power

variable {x y : Binary} {a b i n m : Nat}

/-! Each internal significand has exactly 64 bits. Exponent bounds add on multiplication and are preserved by a square root. -/

def Normal (x : Binary) : Prop :=
  2^63 ≤ x.m ∧ x.m < 2^64

structure Fits (a : Nat) (x : Binary) : Prop where
  normal : Normal x
  lower : -(a : Int) ≤ x.e
  upper : x.e < (a : Int)

theorem Fits.mono (h : Fits a x) (le : a ≤ b) : Fits b x :=
  ⟨h.normal, by have := h.lower;omega, by have := h.upper;omega⟩

theorem Normal.product (hx : Normal x) (hy : Normal y) : Normal (product x y) := by
  have lo : 2^63 * 2^63 ≤ x.m*y.m := Nat.mul_le_mul hx.1 hy.1
  have hi : x.m*y.m < 2^64 * 2^64 := Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2
  unfold Normal Spec.Power.product
  simp only [Nat.shiftRight_eq_div_pow]
  split <;> constructor <;> omega

theorem Fits.product (hx : Fits a x) (hy : Fits b y) : Fits (a+b) (product x y) := by
  have ⟨_,xl,xh⟩ := hx
  have ⟨_,yl,yh⟩ := hy
  refine ⟨hx.normal.product hy.normal,?_,?_⟩
  all_goals simp only [Spec.Power.product]; split <;> omega

theorem rootRange (n i m : Nat) :
    m ≤ rootBits n i m ∧ rootBits n i m < m + 2^i := by
  induction i generalizing m with
  | zero => simp [rootBits]
  | succ i ih =>
    rw [rootBits,Nat.pow_succ]
    dsimp only
    split
    · have := ih (m+2^i);omega
    · have := ih m;omega

theorem Normal.root (hx : Normal x) : Normal (root x) := by
  let n := x.m <<< (if x.e % 2 == 0 then 63 else 64)
  have lo : 2^63 * 2^63 ≤ n := by
    have low := hx.1
    unfold n
    rw [Nat.shiftLeft_eq]
    split <;> omega
  have valid (v : Nat) (hv : 2^63 * 2^63 ≤ v) :
      2^63 ≤ rootBits v 64 0 ∧ rootBits v 64 0 < 2^64 := by
    constructor
    · have step : rootBits v 64 0 = rootBits v 63 (if 2^63 * 2^63 ≤ v then 2^63 else 0) := by
        rw [rootBits]
      rw [step,ite_eq_left hv]
      exact (rootRange v 63 (2^63)).1
    · simpa only [Nat.zero_add] using (rootRange v 64 0).2
  simp only [Normal, Spec.Power.root]
  exact valid n lo

theorem Fits.root (h : Fits a x) : Fits a (root x) := by
  have ⟨_,lo,hi⟩ := h
  exact ⟨h.normal.root,by change _ ≤ x.e/2;omega,by change x.e/2 < _;omega⟩

theorem Fits.reciprocal (h : Fits a x) : Fits (a+1) (reciprocal x) := by
  have ⟨⟨low,high⟩,lo,hi⟩ := h
  unfold Spec.Power.reciprocal
  split
  · exact ⟨h.normal,by dsimp;omega,by dsimp;omega⟩
  · rename_i hne
    simp only [beq_iff_eq] at hne
    have nz : 0 < x.m := by omega
    refine ⟨⟨?_,?_⟩,by dsimp;omega,by dsimp;omega⟩
    · change 2^63 ≤ 2^127 / x.m
      rw [Nat.le_div_iff_mul_le nz];omega
    · change 2^127 / x.m < 2^64
      rw [Nat.div_lt_iff_lt_mul nz];omega

/-! Quantitative exponent bounds for the integer and fractional parts of a real exponent. -/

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

/-! Check the integer and fractional loops against the linked image. Stack accesses are checked separately. -/

open Core AArch64 Interactive

verify_text L.powerInteger .. L.powerCarry_4
verify_text L.powerFraction_4 .. L.skipRoot_4
verify_text L.powerReady_8 .. L.scaleFull_8

end GWBasic.Proofs.Text.Expression.Binary.Power
