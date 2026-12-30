import GWBasic.Proofs.Text.Expression.Builtin.Floor.Magnitude

/-! Test for an exact integer by shifting the quotient back. A normalized aligned value then round-trips through fromNat. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Floor

open Spec (Value)
open Spec.MBF
open Interactive.Entry
open Interactive.Entry.Packed (Normal Storable storable_unpack)

variable {p : Precision} {x : Magnitude} {neg : Bool} {j k n bits : Nat}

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
