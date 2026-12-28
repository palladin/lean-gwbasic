import GWBasic.Proofs.Interactive.Lexical.Weight

namespace GWBasic.Proofs.Interactive.Entry.Flow

open Spec (Code Token Keyword spaces wordChar)
open Spec.Tokenizer

namespace Lexical

variable {x : Token} {xs ys ts : Code} {mode : ContextMode} {c : Char} {cs ds : List Char}

theorem oneDigit (ds : List Char) (all : ∀ c ∈ ds, c.isDigit) (len : ds.length ≤ 1) :
    coefficient ds < 32768 := by
  cases ds with
  | nil => decide
  | cons c ds =>
    have d := Char.isDigit_iff_toNat.mp (all c (by simp))
    have hi : c.toNat ≤ 57 := d.2
    have eq : ds = [] := by simpa using len
    subst ds
    change 0*10 + (c.toNat - 48) < 32768
    omega

private theorem needDigit (cs : List Char) (d : cs.head?.any Char.isDigit) :
    0 < (digits cs).1.length := by
  cases cs with
  | nil => contradiction
  | cons c cs =>
    change c.isDigit = true at d
    rw [digits, ite_eq_left d]
    simp

private theorem numeric_weight (v : Spec.Value) : weight [.numeric v] ≤ 2 := by
  cases v <;> simp [weight, tokenWeight]

theorem decimal_size (target : Bool)
    (start : c.isDigit || (!target && c == '.' && cs.head?.any Char.isDigit)) :
    let part := decimal target (c :: cs)
    weight part.1 + part.2.1.length ≤ (c :: cs).length := by
  have ⟨len, all⟩ := digits_spec (c :: cs)
  have nonempty : 0 < (digits (c :: cs)).1.length ∨
      (digits (c :: cs)).2 = '.' :: cs ∧ cs.head?.any Char.isDigit := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at start
    rcases start with d | ⟨⟨_, rfl⟩, d⟩
    · exact .inl (needDigit _ d)
    · exact .inr ⟨rfl, d⟩
  simp only [decimal, Id.run, pure, Pure.pure]
  generalize digits (c :: cs) = pair at *
  obtain ⟨whole, rest⟩ := pair
  dsimp only [List.length_cons] at *
  split
  · rename_i ref
    have ne : whole ≠ [] := by simp at ref; exact ref.2
    simp only [weight_chars]
    have := reprint all ne
    omega
  have drop := (List.dropWhile_sublist (p := (· == ' ')) (l := rest)).length_le
  generalize eq : rest.dropWhile (· == ' ') = rem at *
  split
  · rename_i tail
    have ⟨ds, _⟩ := digits_spec tail
    have frac : 0 < whole.length ∨ 0 < (digits tail).1.length := by
      rcases nonempty with pos | ⟨rfl, d⟩
      · exact .inl pos
      · have : cs = tail := by simpa using eq
        subst tail
        exact .inr (needDigit cs d)
    have ends := (suffix_size (digits tail).2).1
    have bound : 2 + (suffix (digits tail).2).2.length ≤ cs.length + 1 := by
      rw [List.length_cons] at drop; omega
    dsimp only
    split <;> exact Nat.le_trans (Nat.add_le_add_right (numeric_weight _) _) bound
  · rename_i no
    have pos : 0 < whole.length := by
      rcases nonempty with pos | ⟨rfl, _⟩
      · exact pos
      · exact (no cs (by simpa using eq.symm)).elim
    have ⟨le, plain⟩ := suffix_size rest
    dsimp only
    split
    · change 1 + (suffix rest).2.length ≤ _
      omega
    · rename_i test
      have bound : 2 + (suffix rest).2.length ≤ cs.length + 1 := by
        apply Nat.le_of_not_gt
        intro insufficient
        have small := oneDigit whole all (by omega)
        have simple := plain (by omega)
        simp [simple, small] at test
      exact Nat.le_trans (Nat.add_le_add_right (numeric_weight _) _) bound

end Lexical

end GWBasic.Proofs.Interactive.Entry.Flow
