import GWBasic.Proofs.Interactive.Lexical.Shape

namespace GWBasic.Proofs.Interactive.Entry.Flow

open Spec (Code Token Keyword spaces wordChar)
open Spec.Tokenizer

namespace Lexical

variable {x : Token} {xs ys ts : Code} {mode : ContextMode} {c : Char} {cs ds : List Char}

theorem remarks (cs : List Char) : Shape .remark (cs.map Token.char) := by
  induction cs with
  | nil => exact Shape.empty
  | cons c cs ih => exact ⟨by simp [allowed], ih⟩

theorem fields (q : Bool) (cont : Resume (dataFields q cs).2 xs) :
    Shape (field q) ((dataFields q cs).1.map Token.char ++ xs) := by
  induction cs generalizing q with
  | nil => rw [cont.empty rfl]; exact Shape.empty
  | cons c cs ih =>
    rw [dataFields] at cont ⊢
    split
    · rename_i test
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at test
      obtain ⟨rfl, rfl⟩ := test
      simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true] at cont
      rcases cont.colon cs rfl with rfl | ⟨ys, eq⟩
      · exact Shape.empty
      · subst xs
        exact ⟨by simp [field, allowed], cont.shape.step⟩
    · rename_i no
      rw [ite_eq_right no] at cont
      dsimp only [List.map_cons, List.cons_append]
      have rest := ih (if c == '"' then !q else q) cont
      refine ⟨by cases q <;> simp [allowed, field], ?_⟩
      have mode : stepMode (field q) (.char c) = field (if c == '"' then !q else q) := by
        cases q <;> by_cases quote : c = '"' <;> simp [field, stepMode, quote] at no ⊢
        split <;> simp_all
      rw [mode]
      exact rest

theorem dataHead (boundary : ∀ c more, cs = c :: more → wordChar c = false)
    (cont : Resume (dataFields false cs).2 xs) :
    notLower ((dataFields false cs).1.map Token.char ++ xs) := by
  cases cs with
  | nil => rw [cont.empty rfl]; trivial
  | cons c cs =>
    have nonword := boundary c cs rfl
    simp [wordChar, Char.isAlpha] at nonword
    rw [dataFields] at cont ⊢
    split
    · rename_i test
      rw [ite_eq_left test] at cont
      exact cont.shape.upper
    · exact nonword.1.1.2

private theorem boundary (cs : List Char) :
    ∀ c more, cs.dropWhile wordChar = c :: more → wordChar c = false := by
  intro c more eq
  have stop := List.head?_dropWhile_not wordChar cs
  rw [eq] at stop
  exact stop

theorem words (alpha : c.isAlpha) (cont : Resume (word c cs).2 xs) :
    Shape .code ((word c cs).1 ++ xs) := by
  have stop := boundary cs
  dsimp only [word] at cont ⊢
  simp only [List.length_cons, List.drop_succ_cons, drop_taken] at cont ⊢
  generalize Keyword.read (String.ofList (List.map Char.toUpper (c :: List.takeWhile wordChar cs))) = kw at cont ⊢
  cases kw with
  | some k =>
    cases k <;> try exact keyword (by decide) (by decide) cont.shape
    · rw [cont.empty rfl, List.append_nil]
      refine ⟨⟨rfl, ?_⟩, remarks _⟩
      change notLower ((cs.dropWhile wordChar).map Token.char)
      cases tail : cs.dropWhile wordChar with
      | nil => trivial
      | cons hd tl =>
        have nonword := stop hd tl tail
        simp [wordChar, Char.isAlpha] at nonword
        exact nonword.1.1.2
    · exact ⟨⟨rfl, dataHead stop cont⟩, fields false cont⟩
    · exact regular (c := ':') rfl (by decide) (by decide)
        (keyword (k := .otherwise) (by decide) (by decide) cont.shape)
  | none =>
    dsimp only at cont ⊢
    generalize (if String.ofList (List.map Char.toUpper (c :: List.takeWhile wordChar cs)) == "GO" then spacedGoto (cs.dropWhile wordChar) else none) = go at cont ⊢
    cases go with
    | some => exact keyword (by decide) (by decide) cont.shape
    | none =>
      simp only [String.toList_ofList, List.map_map]
      apply name _ cont.shape
      intro d hd
      have w : wordChar d := by
        rcases List.mem_cons.mp hd with rfl | mem
        · simp [wordChar, alpha]
        · exact taken mem
      constructor <;> intro bad <;> subst d <;> contradiction

end Lexical

end GWBasic.Proofs.Interactive.Entry.Flow
