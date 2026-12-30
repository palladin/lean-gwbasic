import GWBasic.Proofs.Text.Expression.Builtin.Str.Exact

/-! Scaling to seven digits multiplies by ten without losing a bit at any of the required shifts. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

theorem Exact.ten (h : Exact n x) (small : n < 1000000) : Exact (n*10) (x.timesTen .single) := by
  have := h.lower
  have := h.upper
  have := h.lo
  have hi := h.exponent small
  have align := h.aligned
  have quarter : x.m % 4 = 0 := by omega
  simp only [Magnitude.timesTen,Precision.width,quarter,bne_self_eq_false,Bool.false_eq_true,ite_false]
  by_cases carry : x.m + x.m / 4 ≥ 2^(24+8)
  all_goals simp only [carry,ite_false,ite_true]
  · have eq : n * 10 * 2^(160-(x.e+4)).toNat * 8 = x.m * 5 := by
      conv => rhs;rw [h.value,show (160-x.e).toNat = (160-(x.e+4)).toNat + 4 by omega,Nat.pow_add]
      rw [Nat.mul_right_comm n]
      simp only [Nat.mul_assoc]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega
  · have eq : n * 10 * 2^(160-(x.e+3)).toNat * 4 = x.m * 5 := by
      conv => rhs;rw [h.value,show (160-x.e).toNat = (160-(x.e+3)).toNat + 3 by omega,Nat.pow_add]
      rw [Nat.mul_right_comm n]
      simp only [Nat.mul_assoc]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega

theorem up (h : Exact n x) (fuel : Nat) (room : j < fuel) (le : j ≤ 6)
    (lo : 10^(6-j) ≤ n) (hi : n < 10^(6-j+1)) :
    ∃ y, scaleUp .single (below .single 6) fuel x (j+k) = (y,(k : Int)) ∧ Exact (n * 10^j) y := by
  induction j generalizing x n fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have big : ¬ n < 1000000 := by exact Nat.not_lt.mpr lo
      rw [scaleUp,ite_eq_right (mt h.test.mp big)]
      exact ⟨x,by simp,by simpa using h⟩
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have small : n < 1000000 := Nat.lt_of_lt_of_le hi (show 10^(6-(j+1)+1) ≤ 10^6 from
        Nat.pow_le_pow_right (by decide) (by omega))
      rw [scaleUp,ite_eq_left (h.test.mpr small)]
      obtain ⟨y,step,exact'⟩ := ih (h.ten small) fuel (by omega) (by omega)
        (by rw [show 6-j=6-(j+1)+1 by omega,Nat.pow_succ];omega)
        (by rw [Nat.pow_succ,show 6-j=6-(j+1)+1 by omega];omega)
      refine ⟨y,?_,?_⟩
      · rw [show ((j+1 : Nat) : Int)+k-1 = j+(k : Int) by omega]
        exact step
      · rw [Nat.pow_succ',←Nat.mul_assoc]
        exact exact'

end GWBasic.Proofs.Text.Expression.Builtin.Str
