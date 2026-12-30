import GWBasic.Proofs.Text.Encoding

/-! A spelling in the reserved-word table corresponds to a single
byte, and no core keyword can start a reserved spelling. -/

namespace GWBasic.Proofs.Text.Listing

open AArch64 Interactive
open Spec (Code Token Keyword)
open Spec.Tokenizer

theorem plain (c : Char) (xs : Code) :
    Spec.textKeywords.contains (Spec.expand (.char c :: xs)) =
      (wordByte (.char c :: xs)).isSome := by
  have words : Spec.textKeywords = Interpreter.textKeywords.map (·.word) := by decide +kernel
  rw [words,List.contains_map,wordByte,Option.isSome_map,List.isSome_find?]
  congr 1
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, eq_comm]

theorem keyword (k : Keyword) (xs : Code) :
    Spec.textKeywords.contains (Spec.expand (.keyword k :: xs)) = false := by
  have test : ∀ s ∈ Spec.textKeywords, ¬ k.spelling.toList <+: s.toList := by
    cases k <;> decide +kernel
  apply Bool.eq_false_iff.mpr
  intro h
  apply test _ (List.contains_iff_mem.mp h)
  rw [Spec.expand,String.toList_append,String.toList_append,List.append_assoc]
  exact ⟨_,rfl⟩

theorem word_match (c : Char) (cs : List Char) :
    Spec.textKeywords.contains (Spec.expand (word c cs).1) =
      (wordByte (word c cs).1).isSome := by
  dsimp only [word]
  generalize Keyword.read _ = kw
  cases kw with
  | some k =>
    cases k
    case otherwise => exact plain ':' [.keyword .otherwise]
    all_goals
      dsimp only
      rw [keyword]
      rfl
  | none =>
    dsimp only
    generalize (if String.ofList (List.map Char.toUpper (c :: List.takeWhile Spec.wordChar cs)) == "GO" then
      spacedGoto ((c :: cs).drop (c :: cs.takeWhile Spec.wordChar).length) else none) = go
    cases go with
    | some => exact keyword .goTo []
    | none =>
      simp only [String.toList_ofList,List.map_cons]
      exact plain _ _

theorem alpha_chunk (c : Char) (low : 32 ≤ c.toNat) (high : c.toNat ≤ 126)
    (alpha : c.isAlpha) (cs : List Char) (target : Bool) :
    Spec.textKeywords.contains (Spec.expand (chunk target c cs).1) =
      (wordByte (chunk target c cs).1).isSome := by
  have ok : ∀ d : UInt8, (Char.ofNat d.toNat).isAlpha →
      (Char.ofNat d.toNat).isDigit = false ∧ Char.ofNat d.toNat ≠ '.' ∧ Char.ofNat d.toNat ≠ '\'' ∧
        Char.ofNat d.toNat ≠ '"' ∧ Char.ofNat d.toNat ≠ '?' ∧ Char.ofNat d.toNat ≠ '&' := by decide +kernel
  specialize ok c.toNat.toUInt8
  have code : c.toNat.toUInt8.toNat = c.toNat := by change c.toNat % 256 = _; omega
  rw [code,Char.ofNat_toNat] at ok
  obtain ⟨digit,point,ap,qt,short,amp⟩ := ok alpha
  simp [chunk,digit,point,Spec.Tokenizer.read,alpha]
  exact word_match c cs

end GWBasic.Proofs.Text.Listing
