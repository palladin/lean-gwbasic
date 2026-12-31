import GWBasic.Proofs.Interactive.Conversion.Promote
import GWBasic.Spec.Expression

namespace GWBasic.Proofs.Text.Expression.Builtin.Floor

open Spec.MBF
open Interactive.Entry
open Interactive.Entry.Packed (Storable storable_unpack)

variable {p : Precision} {x : Magnitude} {neg : Bool} {k n bits : Nat}

/-! Relate the exponent and discarded bits to INT's signed rounding rule. -/

def scale (p : Precision) := 136 + p.width

def shift (p : Precision) (x : Magnitude) := (128 + (p.width : Int) + 8 - x.e).toNat

def whole (p : Precision) (x : Magnitude) (neg : Bool) :=
  let unit := 2 ^ shift p x
  x.m / unit + if neg && x.m % unit != 0 then 1 else 0

def rounded (p : Precision) (x : Magnitude) (neg : Bool) :=
  if x.e ≥ 128 + (p.width : Int) then x else fromNat p (whole p x neg)

structure Data (p : Precision) (x : Magnitude) (neg : Bool) : Prop where
  ok : Storable p x
  aligned : x.m % 256 = 0
  zero : x.m = 0 → neg = false

theorem unpacked (fit : bits < 2^(p.width+8)) : Data p (unpack p bits) (sign p bits) := by
  refine ⟨storable_unpack _ _ fit,?_,Interactive.Entry.Conversion.sign_zero⟩
  simp only [unpack]
  split <;> simp

theorem Data.upper (h : Data p x neg) : x.m < 2^(p.width+8) := by
  rcases h.ok with e|⟨norm,_⟩
  · rw [e];exact Nat.pow_pos (by decide)
  · exact norm.2

theorem Data.fits (h : Data p x neg) : x.m < 2^64 := by
  have := h.upper
  cases p <;> simp only [Precision.width] at this <;> omega

theorem Data.exponent (h : Data p x neg) : 0 ≤ x.e ∧ x.e ≤ 255 := by
  rcases h.ok with e|⟨_,pos,hi⟩
  · rw [e];decide
  · omega

theorem Data.bound (h : Data p x neg) (small : x.e < scale p) :
    whole p x neg < 2^64 := by
  have := h.fits
  have k : 1 ≤ shift p x := by unfold shift;unfold scale at small;omega
  have lt : 2 ≤ 2 ^ shift p x := Nat.pow_le_pow_right (n := 2) (by decide) k
  have div := Nat.div_le_div_left lt (by decide : 0 < 2) (a := x.m)
  unfold whole
  dsimp only
  split <;> omega

theorem Data.sign (h : Data p x neg) (zero : whole p x neg = 0) : neg = false := by
  by_cases z : x.m = 0
  · exact h.zero z
  by_cases b : neg = false
  · exact b
  have nb : neg = true := by cases neg <;> simp_all
  simp only [whole,nb,Bool.true_and] at zero
  have := Nat.mod_add_div x.m (2 ^ shift p x)
  split at zero
  · simp at zero
  · rename_i eq
    simp at eq
    rw [eq,show x.m / 2 ^ shift p x = 0 by omega,Nat.mul_zero] at this
    omega

theorem smallNat (lt : n < 2^64) :
    Storable p (fromNat p n) ∧ (fromNat p n).m % 256 = 0 ∧ ((fromNat p n).m = 0 → n = 0) := by
  by_cases zero : n = 0
  · subst n; exact ⟨.inl (by simp [fromNat]), by simp [fromNat], fun _ => rfl⟩
  have norm := Packed.Normalize.normal p zero (by omega)
  have size := Packed.Normalize.size zero lt
  refine ⟨.inr ⟨norm, ?_, ?_⟩, ?_, fun h => False.elim (norm.nonzero h)⟩
  all_goals simp [fromNat, zero] <;> omega

theorem Data.result (h : Data p x neg) : Data p (rounded p x neg) neg := by
  unfold rounded
  split
  · exact h
  rename_i less
  obtain ⟨ok,align,zero⟩ := smallNat (p := p) (h.bound (by unfold scale;omega))
  exact ⟨ok,align,fun eq => h.sign (zero eq)⟩

/-! Test for an exact integer by shifting the quotient back. A normalized aligned value then round-trips through fromNat. -/

theorem scale_eq (h : x.e < scale p) :
    shift p x + x.e.toNat = scale p ∨ x.e < 0 := by
  unfold shift scale
  unfold scale at h
  omega

theorem shift_range (lo : 129 ≤ x.e) (hi : x.e < scale p) :
    1 ≤ shift p x ∧ shift p x < p.width+8 ∧ shift p x < 64 := by
  have t := scale_eq hi
  cases p <;> simp only [scale,Precision.width] at * <;> omega

theorem reassemble (h : Data p x neg) (lo : 129 ≤ x.e) (hi : x.e < scale p)
    (divides : x.m % 2 ^ shift p x = 0) :
    fromNat p (x.m / 2 ^ shift p x) = x := by
  let k := shift p x
  let n := x.m / 2 ^ k
  have low : 2^(p.width+7) ≤ x.m := by
    rcases h.ok with e|⟨norm,_⟩
    · rw [e] at lo;contradiction
    exact norm.1
  have high := h.upper
  have back : n * 2^k = x.m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero divides)
  have nz : n ≠ 0 := by
    intro eq
    rw [eq,Nat.zero_mul] at back
    have := Nat.pow_pos (n := p.width+7) (by decide : 0 < 2)
    omega
  have fits : n < 2^(p.width+8) := Nat.lt_of_le_of_lt (Nat.div_le_self ..) high
  have top := Nat.log2_self_le nz
  have lower := Nat.mul_le_mul_right (2^k) top
  have upper := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n))
    (Nat.pow_pos (n := k) (by decide : 0 < 2))
  rw [←Nat.pow_add,back] at lower
  rw [←Nat.pow_add,back] at upper
  have a : n.log2 + k < p.width + 8 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt lower high)
  have b : p.width + 7 < n.log2 + 1 + k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt low upper)
  have pos := scale_eq hi
  unfold scale at pos
  change k + x.e.toNat = _ ∨ _ at pos
  change fromNat p n = x
  rw [Packed.Normalize.fromNat_spec p nz fits (by omega),Packed.Normalize.aligned,
    Packed.Normalize.count,show p.width + 8 - (n.log2+1) = k by omega,back,
    show p.width + 8 - p.width = 8 by omega,show (2 : Nat)^8 = 256 from rfl,
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.aligned),Packed.Normalize.exponent,
    show ((128 + (n.log2+1) : Nat) : Int) = x.e by omega]

theorem already (h : Data p x neg) (large : 128 + (p.width : Int) ≤ x.e) :
    x.m % 2 ^ shift p x = 0 := by
  have small : shift p x ≤ 8 := by unfold shift;omega
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 small) (Nat.dvd_of_mod_eq_zero h.aligned))

theorem below (h : Data p x neg) (hi : x.e < scale p) :
    rounded p x neg = fromNat p (whole p x neg) := by
  unfold rounded
  split
  · rename_i big
    have divides := already h big
    simp only [whole,divides,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,ite_false,Nat.add_zero]
    exact (reassemble h (by cases p <;> simp [Precision.width] at big <;> omega) hi divides).symm
  · rfl

end GWBasic.Proofs.Text.Expression.Builtin.Floor
