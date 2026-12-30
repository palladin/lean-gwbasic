import GWBasic.Proofs.Text.Expression.Builtin.Str.Scale

/-! Decimal scaling appends zeros. Removing trailing zeros and restoring the original field width recovers the integer spelling. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

theorem zeros_added (pos : 0 < n) (j : Nat) :
    (toString (n * 10^j)).toList = (toString n).toList ++ zeros j := by
  induction j with
  | zero => simp [zeros]
  | succ j ih =>
    rw [Nat.toString_eq_ofList_toDigits,String.toList_ofList] at ih
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.toString_eq_ofList_toDigits,
      Nat.toDigits_of_base_le (by decide) (by have := Nat.mul_pos pos (Nat.pow_pos (n := j) (by decide : 0 < 10));omega),
      Nat.mul_div_cancel _ (by decide : 0 < 10),Nat.mul_mod_left,String.toList_ofList,
      ih,List.append_assoc]
    simp [zeros,List.replicate_succ',show Nat.digitChar 0 = '0' from rfl]

def trimmed (cs : List Char) := (cs.reverse.dropWhile (· == '0')).reverse

theorem trim (cs : List Char) : ∃ k, cs = trimmed cs ++ zeros k := by
  have split (xs : List Char) : ∃ k, xs = zeros k ++ xs.dropWhile (· == '0') := by
    induction xs with
    | nil => exact ⟨0,rfl⟩
    | cons c xs ih =>
      by_cases zero : c = '0'
      · subst c
        obtain ⟨k,eq⟩ := ih
        refine ⟨k+1,?_⟩
        simp only [zeros,List.replicate_succ,List.cons_append,List.dropWhile_cons,beq_self_eq_true,ite_true]
        exact congrArg (List.cons '0') eq
      · exact ⟨0,by simp [zeros,zero]⟩
  obtain ⟨k,eq⟩ := split cs.reverse
  exact ⟨k,by simpa [trimmed,zeros] using congrArg List.reverse eq⟩

theorem trim_zeros (cs : List Char) (k : Nat) : trimmed (cs ++ zeros k) = trimmed cs := by
  simp only [trimmed,zeros,List.reverse_append,List.reverse_replicate]
  rw [List.dropWhile_append_of_pos (by intro a h;rw [(List.mem_replicate.mp h).2];simp)]

theorem fixed_integer (cs : List Char) (count : cs.length = k+1) :
    (trimmed cs).length ≤ k+1 ∧ fixed (trimmed cs) (k+1 : Int) = String.ofList cs := by
  obtain ⟨j,eq⟩ := trim cs
  have len := congrArg List.length eq
  rw [List.length_append,zeros,List.length_replicate,count] at len
  refine ⟨by omega,?_⟩
  rw [fixed,ite_eq_right (by omega),ite_eq_left (by omega),show ((k : Int)+1).toNat-(trimmed cs).length = j by omega,
    ←eq]

end GWBasic.Proofs.Text.Expression.Builtin.Str
