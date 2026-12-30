import GWBasic.Proofs.Interactive.Conversion.Promote
import GWBasic.Spec.Expression

/-! Relate the exponent and discarded bits to INT's signed rounding rule. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Floor

open Spec (Value)
open Spec.MBF
open Interactive.Entry
open Interactive.Entry.Packed (Normal Storable storable_unpack)

variable {p : Precision} {x : Magnitude} {neg : Bool} {j k n bits : Nat}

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

end GWBasic.Proofs.Text.Expression.Builtin.Floor
