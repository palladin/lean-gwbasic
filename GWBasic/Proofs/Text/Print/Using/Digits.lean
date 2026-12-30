import GWBasic.Proofs.Text.Print.Using.Field

/-! Read decimal digits from right to left, inserting a decimal point exactly when the final fractional digit is written. -/

namespace GWBasic.Proofs.Text.Print.Using

open Spec (Value)
open Spec.MBF (Precision magnitude precision zeros decimalDigits unpack)
variable {n k i j places width : Nat} {e : Int} {v : Value} {p : Precision}


def body (n places : Nat) := point places (digits n places)

theorem one (small : n < 10) : (toString n).toList = [n.digitChar] := by
  rw [Nat.toString_eq_ofList_toDigits,Nat.toDigits_of_lt_base small,String.toList_ofList]

theorem many (large : 10 ≤ n) :
    (toString n).toList = (toString (n / 10)).toList ++ [(n % 10).digitChar] := by
  rw [Nat.toString_eq_ofList_toDigits,Nat.toDigits_of_base_le (by decide) large,
    Nat.toString_eq_ofList_toDigits,String.toList_ofList,String.toList_ofList]

theorem pos (n : Nat) : 0 < (toString n).toList.length := by
  by_cases small : n < 10
  · rw [one small];simp
  rw [many (by omega),List.length_append,List.length_singleton]
  omega

theorem digits_zero (n : Nat) : digits n 0 = (toString n).toList := by
  dsimp only [digits]
  rw [show 0+1-(toString n).toList.length = 0 by have := pos n;omega]
  rfl

theorem digits_succ (n k : Nat) :
    digits n (k+1) = digits (n/10) k ++ [(n%10).digitChar] := by
  by_cases small : n < 10
  · rw [digits,digits,one small,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,one (n:=0) (by decide)]
    simp only [List.length_singleton,Nat.add_sub_cancel,zeros,List.replicate_succ',List.append_assoc]
    rfl
  dsimp only [digits]
  rw [many (by omega),List.length_append,List.length_singleton,
    Nat.add_sub_add_right,List.append_assoc]

theorem body_zero (n : Nat) : body n 0 = (toString n).toList := by
  rw [body,digits_zero];rfl

theorem body_one (n : Nat) :
    body n 1 = body (n/10) 0 ++ ['.',(n%10).digitChar] := by
  rw [body_zero,body,digits_succ,digits_zero]
  simp [point]

theorem body_many (n k : Nat) :
    body n (k+2) = body (n/10) (k+1) ++ [(n%10).digitChar] := by
  rw [body,body,digits_succ]
  let ds := digits (n/10) (k+1)
  simp only [point,List.length_append,List.length_singleton,Nat.add_sub_add_right,
    beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero _),Bool.false_eq_true,ite_false]
  rw [List.take_append_of_le_length (Nat.sub_le ds.length (k+1)),
    List.drop_append_of_le_length (Nat.sub_le ds.length (k+1))]
  simp only [ds,List.append_assoc]

end GWBasic.Proofs.Text.Print.Using
