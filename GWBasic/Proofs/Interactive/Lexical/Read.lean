import GWBasic.Proofs.Interactive.Lexical.Text

namespace GWBasic.Proofs.Interactive.Entry.Flow

open Spec (Code Token Keyword spaces wordChar)
open Spec.Tokenizer

namespace Lexical

variable {x : Token} {xs ys ts : Code} {mode : ContextMode} {c : Char} {cs ds : List Char}

private theorem inside (chars : List Char) (notQuote : ∀ c ∈ chars, c ≠ '"')
    (rest : Shape .quoted xs) : Shape .quoted (chars.map Token.char ++ xs) := by
  induction chars with
  | nil => exact rest
  | cons c cs ih =>
    have ne := notQuote c (by simp)
    exact ⟨by simp [allowed], by simpa [stepMode, ne] using ih (fun d hd => notQuote d (by simp [hd]))⟩

private theorem string (cont : Resume (quoted cs).2 xs) :
    Shape .code ((quoted cs).1 ++ xs) := by
  dsimp only [quoted] at cont ⊢
  simp only [List.map_append, List.map_cons, List.cons_append, List.append_assoc]
  refine ⟨fun _ => rfl, inside _ ?_ ?_⟩
  · intro c h; have test := taken h; exact bne_iff_ne.mp test
  · split
    · rename_i eq
      rw [cont.empty (by simp [List.isEmpty_iff.mp eq])]
      exact Shape.empty
    · exact ⟨by simp [allowed], cont.shape⟩

private theorem radix_base (cs : List Char) : (radix cs).1 = .hex ∨ (radix cs).1 = .octal := by
  dsimp only [radix]
  split <;> repeat' first | exact .inl rfl | exact .inr rfl | split

private theorem base (cont : Resume (Spec.Tokenizer.read '&' cs).2 xs) :
    Shape .code ((Spec.Tokenizer.read '&' cs).1 ++ xs) := by
  have chars : ∀ d ∈ (radix cs).2.takeWhile (radixDigit (radix cs).1), d ≠ '"' ∧ d ≠ '\'' := by
    intro d mem
    have eq := taken mem
    constructor <;> intro bad <;> subst d <;> unfold radixDigit at eq <;> split at eq <;> contradiction
  have rest := name chars cont.shape
  dsimp only [Spec.Tokenizer.read] at *
  rcases radix_base cs with tag | tag <;> rw [tag] at rest ⊢ <;> exact ⟨rfl, rest⟩

theorem read (cont : Resume (Spec.Tokenizer.read c cs).2 xs) :
    Shape .code ((Spec.Tokenizer.read c cs).1 ++ xs) := by
  by_cases apostrophe : c = '\''
  · subst c
    rw [cont.empty rfl, List.append_nil]
    exact ⟨fun _ => rfl, remarks cs⟩
  by_cases quote : c = '"'
  · subst c; exact string cont
  by_cases short : c = '?'
  · subst c; exact keyword (by decide) (by decide) cont.shape
  by_cases amp : c = '&'
  · subst c; exact base cont
  simp only [Spec.Tokenizer.read] at cont ⊢
  by_cases alpha : c.isAlpha
  · rw [ite_eq_left alpha] at cont ⊢
    exact words alpha cont
  · rw [ite_eq_right alpha] at cont ⊢
    simp [Char.isAlpha] at alpha
    exact regular alpha.2 quote apostrophe cont.shape

end Lexical

end GWBasic.Proofs.Interactive.Entry.Flow
