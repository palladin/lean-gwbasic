import GWBasic.Proofs.Text.Print.Using.Digits

/-! The characters still to be written in the right-to-left digit loop. The loop must emit an integer digit even if the whole part is zero. -/

namespace GWBasic.Proofs.Text.Print.Using

open Spec (Value)
open Spec.MBF (Precision magnitude precision zeros decimalDigits unpack)
variable {n k i j places width : Nat} {e : Int} {v : Value} {p : Precision}


def live (n i places : Nat) := i ≤ places ∨ n ≠ 0

def remaining (n i places : Nat) :=
  if i ≤ places ∨ n ≠ 0 then body n (places-i) else []

def part (n i places : Nat) :=
  if i+1 = places then ['.',(n%10).digitChar] else [(n%10).digitChar]

theorem start (n places : Nat) : remaining n 0 places = body n places := by
  simp [remaining]

theorem done (h : ¬ live n i places) : remaining n i places = [] := ite_eq_right h

theorem nextDigit (h : live n i places) :
    remaining n i places = remaining (n/10) (i+1) places ++ part n i places := by
  unfold live at h
  rw [remaining,ite_eq_left h]
  by_cases lt : i+1 < places
  · obtain ⟨k,eq⟩ : ∃ k, places-i = k+2 := ⟨places-i-2,by omega⟩
    rw [eq,body_many,remaining,ite_eq_left (.inl (by omega)),show places-(i+1) = k+1 by omega,
      part,ite_eq_right (by omega)]
  by_cases eq : i+1 = places
  · rw [show places-i = 1 by omega,body_one,remaining,ite_eq_left (.inl (by omega)),
      show places-(i+1) = 0 by omega,part,ite_eq_left eq]
  rw [show places-i = 0 by omega,body_zero,part,ite_eq_right eq]
  by_cases small : n < 10
  · rw [one small,Nat.mod_eq_of_lt small,done (by unfold live;omega)];rfl
  rw [many (by omega),remaining,ite_eq_left (.inr (by omega)),show places-(i+1) = 0 by omega,body_zero]

theorem nonempty (h : live n i places) : 0 < (remaining n i places).length := by
  rw [nextDigit h,List.length_append,part]
  split <;> simp <;> omega

theorem bound (h : n < 10^90) (short : places ≤ 24) : (body n places).length ≤ 91 := by
  have count (k m : Nat) (lt : m < 10^(k+1)) : (toString m).toList.length ≤ k+1 := by
    induction k generalizing m with
    | zero => rw [one (by omega)];simp
    | succ k ih =>
      by_cases small : m < 10
      · rw [one small];simp
      rw [many (by omega),List.length_append,List.length_singleton]
      rw [Nat.pow_succ] at lt
      have := ih (m/10) (by omega)
      omega
  have len := count 89 n h
  have total : (digits n places).length ≤ 90 := by
    simp only [digits,zeros,List.length_append,List.length_replicate];omega
  unfold body point
  split
  · exact Nat.le_trans total (by decide)
  rw [List.length_append,List.length_append,List.length_singleton,List.length_take,List.length_drop]
  omega

end GWBasic.Proofs.Text.Print.Using
