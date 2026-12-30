import GWBasic.Spec.Numeric.Functions

/-! Each internal significand has exactly 64 bits. Exponent bounds add on multiplication and are preserved by a square root. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec (Value Evaluation)
open Spec.Power
variable {x y : Binary} {a b i j n m : Nat}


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

end GWBasic.Proofs.Text.Expression.Binary.Power
