import GWBasic.Proofs.Interactive.Control.Split

/-! A statement starting with a character is either an implicit
assignment or a syntax error. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open Spec (Code Token)
open Spec.Parser (skipSeparators splitStatement assignment)

private theorem firstChar {c : Char} {code xs : Code}
    (start : skipSeparators code = .char c :: xs) (plain : c ≠ '\'') :
    ∃ rest, (splitArgs (.char c :: xs)).1 = .char c :: rest := by
  have stop := List.head?_dropWhile_not (fun t => t == Token.char ' ' || t == .char ':') code
  unfold skipSeparators at start
  rw [start] at stop
  have ne : c ≠ ':' := (show c ≠ ' ' ∧ c ≠ ':' by simpa using stop).2
  simp [splitArgs, splitStatement.split, ne, plain]

theorem upperChar {c : Char} (upper : c.isLower = false) :
    c.isAlpha = true ↔ 65 ≤ c.toNat ∧ c.toNat < 91 := by
  simp only [Char.isAlpha, upper, Bool.or_false, Char.isUpper, decide_eq_true_eq,
    ge_iff_le, UInt32.le_iff_toNat_le, show 'A'.val.toNat = 65 from rfl, show 'Z'.val.toNat = 90 from rfl]
  change 65 ≤ c.toNat ∧ c.toNat ≤ 90 ↔ _
  omega

theorem implicitParse {c : Char} {code xs : Code}
    (start : skipSeparators code = .char c :: xs) (plain : c ≠ '\'') :
    Spec.parseStatement code =
      parsed (splitArgs (.char c :: xs)).2 (assignment (splitArgs (.char c :: xs)).1) := by
  have split : splitStatement (.char c :: xs) = splitArgs (.char c :: xs) := by
    rw [splitStatement]
    · rfl
    all_goals simp [plain]
  obtain ⟨rest, eq⟩ := firstChar start plain
  rw [Spec.parseStatement, start, split]
  generalize splitArgs (.char c :: xs) = pair at *
  obtain ⟨body, tail⟩ := pair
  dsimp only at eq ⊢
  subst body
  cases assignment (.char c :: rest) <;> rfl

theorem invalidChar (correction : Correction) (c : Char) (no : ¬(65 ≤ c.toNat ∧ c.toNat < 91)) :
    Handle (.char c) := by
  intro s p stop gas m xs h start plain _ enough
  have upper := h.tokens start
  have nonletter := mt (upperChar (upper.shape.char rfl)).mp no
  have comment : c ≠ '\'' := fun eq => plain (by rw [eq])
  obtain ⟨_, eq⟩ := firstChar start comment
  rw [Spec.execute, implicitParse start comment, eq, assignment, tokenPC, ite_eq_right no]
  simp only [nonletter]
  exact correction h (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
