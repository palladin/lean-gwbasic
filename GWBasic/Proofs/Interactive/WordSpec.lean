import GWBasic.Proofs.Interactive.GoTo

/-! Connect the candidate bytes, keyword table and unconsumed input
to the source tokenizer's whole-word operation. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Names

open Reader (chars tokens)
open Spec.Tokenizer (chunk nextMode spacedGoto)

def lookupName (name : List UInt8) := Spec.Keyword.read (String.ofList (chars name))

def resolve (name xs : List UInt8) : Option Spec.Keyword → Spec.Code × List Char
  | some .rem => (.keyword .rem :: tokens xs, [])
  | some .data =>
    let (text, rest) := Spec.Tokenizer.dataFields false (chars xs)
    (.keyword .data :: text.map Spec.Token.char, rest)
  | some .otherwise => ([.char ':', .keyword .otherwise], chars xs)
  | some k => ([.keyword k], chars xs)
  | none =>
    match if name = [71,79] then spacedGoto (chars xs) else none with
    | some after => ([.keyword .goTo], after)
    | none => (tokens name, chars xs)

theorem upper_spec : ∀ b : UInt8, char (upper b) = (char b).toUpper := by decide +kernel

theorem upper_chars (xs : List UInt8) :
    (chars xs).map Char.toUpper = chars (xs.map upper) := by
  induction xs with
  | nil => rfl
  | cons b tail ih =>
    change (char b).toUpper :: (chars tail).map Char.toUpper =
      char (upper b) :: chars (tail.map upper)
    rw [upper_spec, ih]

private theorem is_go (xs : List UInt8) :
    (String.ofList (chars xs) == "GO") = decide (xs = [71,79]) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    apply Radix.chars_injective
    have := congrArg String.toList h
    rw [String.toList_ofList] at this
    exact this
  · rintro rfl; rfl

theorem first_letter : ∀ b : UInt8, tokenPC b = pc%L.word →
    (char b).isAlpha = true ∧ (char b).isDigit = false ∧ char b ≠ '.' ∧
    char b ≠ '\'' ∧ char b ≠ '"' ∧ char b ≠ '&' ∧ char b ≠ '?' ∧
    char (upper b) ≠ ':' := by decide +kernel

theorem word_spec {b : UInt8} (whereTo : tokenPC b = pc%L.word) (xs : List UInt8) (target : Bool) :
    let name := (takeName b xs).map upper
    let tail := xs.drop (xs.takeWhile nameChar).length
    let parsed := resolve name tail (lookupName name)
    chunk target (char b) (chars xs) = (parsed.1, parsed.2, false) := by
  obtain ⟨alpha, digit, dot, apostrophe, quote, radix, print, _⟩ := first_letter b whereTo
  have asWord : chunk target (char b) (chars xs) =
      ((Spec.Tokenizer.word (char b) (chars xs)).1,
       (Spec.Tokenizer.word (char b) (chars xs)).2, false) := by
    simp only [chunk, digit, beq_eq_false_iff_ne.mpr dot, Bool.and_false,
      Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false, Spec.Tokenizer.read]
    simp [alpha]
  have take : char b :: (chars xs).takeWhile Spec.wordChar = chars (takeName b xs) := by
    unfold chars
    rw [List.takeWhile_map]
    rfl
  have drop : (char b :: chars xs).drop (chars (takeName b xs)).length =
      chars (xs.drop (xs.takeWhile nameChar).length) := by
    simp [chars, takeName]
  rw [asWord, Spec.Tokenizer.word, take]
  dsimp only
  rw [upper_chars, drop]
  generalize (takeName b xs).map upper = name
  unfold lookupName
  cases Spec.Keyword.read (String.ofList (chars name)) with
  | none =>
    simp only [resolve, is_go, decide_eq_true_eq, String.toList_ofList, tokens]
    rfl
  | some k => cases k <;> rfl

theorem field_end (q : Bool) (xs : List Char) :
    let after := (Spec.Tokenizer.dataFields q xs).2
    after = [] ∨ after.head? = some ':' := by
  induction xs generalizing q with
  | nil => exact .inl rfl
  | cons c xs ih =>
    rw [Spec.Tokenizer.dataFields]
    split
    · rename_i h
      have := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
      subst c
      exact .inr rfl
    · exact ih _

theorem data_mode {xs rest text : List UInt8} {expected actual : Bool}
    (h : Spec.Tokenizer.dataFields false (chars xs) = (chars text, chars rest)) :
    ModeOK expected actual rest := by
  have end_ := field_end false (chars xs)
  rw [h] at end_
  cases rest with
  | nil => exact Or.inr (Or.inl rfl)
  | cons b tail =>
    have eq : char b = ':' := Option.some.inj (end_.resolve_left (by simp [chars]))
    have byte : b = 58 := beq_iff_eq.mp ((char_is b 58).symm.trans (beq_iff_eq.mpr eq))
    subst b
    exact Or.inr (Or.inr rfl)

def destination (xs : List UInt8) :=
  ((chars xs).dropWhile (· == ' ')).head?.any Char.isDigit

theorem keyword_mode {b : UInt8} (start : char b ≠ '?') (target : Bool) (k : Spec.Keyword)
    (xs : List UInt8) :
    nextMode target (char b) [.keyword k] (chars xs) =
      if k.mayJump then destination xs else k.expectsLine := by
  simp [nextMode, start, destination]

theorem name_mode {b : UInt8} {name : List UInt8} (start : char (upper b) ≠ ':')
    (target : Bool) (tail : List Char) :
    nextMode target (char b) (tokens (upper b :: name)) tail = target := by
  change nextMode _ _ (.char (char (upper b)) :: tokens name) tail = _
  simp [nextMode, start]

end Names
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
