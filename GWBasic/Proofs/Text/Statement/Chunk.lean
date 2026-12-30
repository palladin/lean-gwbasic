import GWBasic.Proofs.Text.Unpack

/-! The three scanner results that can affect a statement boundary are separators,
the synthesized colon before ELSE, and the literal fields of DATA. -/

namespace GWBasic.Proofs.Text.Screen

open Interactive
open Interactive.Entry.Store (Text)
open Spec (Token Code Keyword)
open Spec.Tokenizer
open Spec.Parser (skipSeparators)

variable {xs ys : Code} {cs : List Char} {c : Char} {target : Bool} {k : Nat}

def Aligned (xs : Code) := ∃ k target cs, Text cs ∧ xs = Record.pack k target cs

def Begins (xs : Code) := Aligned xs ∨ ∃ ys, xs = .keyword .otherwise :: ys

namespace Piece

inductive Shape : Code → List Char → Prop
  | plain {t : Token} {xs : Code} {tail : List Char}
      (space : t ≠ .char ' ') (colon : t ≠ .char ':') (data : t ≠ .keyword .data) :
      Shape (t::xs) tail
  | one {c : Char} {tail : List Char} : Shape [.char c] tail
  | otherwise {tail : List Char} : Shape [.char ':',.keyword .otherwise] tail
  | fields (ds : List Char) :
      Shape (.keyword .data :: (dataFields false ds).1.map Token.char) (dataFields false ds).2

theorem firstDigit (n : Nat) : ∃ c cs, (toString n).toList = c :: cs ∧ c.isDigit := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits]
  suffices ∀ fuel n cs, ∃ d ds, Nat.toDigitsCore 10 (fuel+1) n cs = d::ds ∧ d.isDigit from this _ _ _
  intro fuel
  induction fuel with
  | zero =>
    intro n cs
    rw [Nat.toDigitsCore.eq_2]
    have digit : ∀ b : Fin 10, b.val.digitChar.isDigit := by decide
    specialize digit ⟨n % 10, Nat.mod_lt _ (by decide)⟩
    dsimp only
    split <;> exact ⟨_,_,rfl,digit⟩
  | succ k ih =>
    intro n cs
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    split
    · have digit : ∀ b : Fin 10, b.val.digitChar.isDigit := by decide
      exact ⟨_,_,rfl,digit ⟨n % 10, Nat.mod_lt _ (by decide)⟩⟩
    · exact ih _ _

theorem number (target : Bool) (cs : List Char) :
    Shape (decimal target cs).1 (decimal target cs).2.1 := by
  dsimp only [decimal,Id.run,pure,Pure.pure]
  generalize digits cs = z
  obtain ⟨ds,ys⟩ := z
  dsimp only
  split
  · obtain ⟨d,ts,eq,digit⟩ := firstDigit (coefficient ds)
    rw [eq,List.map_cons]
    exact .plain (fun h => by cases h;contradiction) (fun h => by cases h;contradiction) nofun
  split <;> exact .plain nofun nofun nofun

theorem keyword (alpha : c.isAlpha) (cs : List Char) :
    Shape (word c cs).1 (word c cs).2 := by
  dsimp only [word]
  generalize Keyword.read _ = kw
  cases kw with
  | some k =>
    cases k with
    | data => exact .fields _
    | otherwise => exact .otherwise
    | _ => exact .plain nofun nofun nofun
  | none =>
    dsimp only
    split
    · exact .plain nofun nofun nofun
    · simp only [String.toList_ofList,List.map_cons]
      have upper := (Measure.upper c).1.trans alpha
      refine .plain ?_ ?_ nofun
      all_goals intro eq;rw [Token.char.inj eq] at upper;contradiction

theorem read (c : Char) (cs : List Char) :
    Shape (Spec.Tokenizer.read c cs).1 (Spec.Tokenizer.read c cs).2 := by
  unfold Spec.Tokenizer.read
  split
  · exact .plain nofun nofun nofun
  · exact .plain nofun nofun nofun
  · exact .plain nofun nofun nofun
  · have base : (radix cs).1 = .hex ∨ (radix cs).1 = .octal := by
      dsimp only [radix]
      split <;> repeat' first | exact .inl rfl | exact .inr rfl | split
    dsimp only
    rcases base with h | h <;> rw [h] <;> exact .plain nofun nofun nofun
  · split
    · exact keyword (by assumption) _
    · exact .one

theorem scan (target : Bool) (c : Char) (cs : List Char) :
    Shape (Record.unit c (chunk target c cs).1) (chunk target c cs).2.1 := by
  unfold Record.unit
  split
  · unfold chunk
    split
    · exact number _ _
    · exact read _ _
  · exact .one

end Piece

end GWBasic.Proofs.Text.Screen
