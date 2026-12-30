import GWBasic.Proofs.Text.Screen.Initial

/-! Ordinary keyword tokens terminate their lexical chunk. In
particular, the source expression after CLS or RUN starts at a chunk
boundary, so its function names are compressed as whole words. -/

namespace GWBasic.Proofs.Text.Expression

open Interactive
open Interactive.Entry.Store (Text)
open Screen (Aligned)
open Spec (Code Token Keyword)
open Spec.Tokenizer
open Statement (Fragment normalized)

namespace KeywordEnd

variable {xs ys zs : Code} {key : Keyword} {target : Bool} {c : Char} {cs : List Char}

def Last (key : Keyword) : Code → Prop
  | [] => True
  | t::ts => (t = .keyword key → ts = []) ∧ Last key ts

theorem single (t : Token) : Last key [t] := ⟨fun _ => rfl,trivial⟩

theorem chars (cs : List Char) (f : Char → Char := id) :
    Last key (cs.map fun c => .char (f c)) := by
  induction cs with
  | nil => trivial
  | cons c cs ih => exact ⟨nofun,ih⟩

theorem numeric (target : Bool) (cs : List Char) : Last key (decimal target cs).1 := by
  dsimp only [decimal, Id.run, pure, Pure.pure]
  generalize digits cs = z
  obtain ⟨ds,ys⟩ := z
  dsimp only
  split
  · exact chars _
  split <;> exact single _

theorem wordEnd (notRem : key ≠ .rem) (notData : key ≠ .data) (c : Char) (cs : List Char) :
    Last key (word c cs).1 := by
  dsimp only [word]
  generalize Keyword.read _ = kw
  cases kw with
  | some k =>
    cases k with
    | rem | data => exact ⟨fun eq => False.elim (by cases eq; contradiction),chars _⟩
    | otherwise => exact ⟨nofun,single _⟩
    | _ => exact single _
  | none =>
    dsimp only
    split
    · exact single _
    · exact chars _

theorem lexical (notRem : key ≠ .rem) (notData : key ≠ .data) (target : Bool)
    (c : Char) (cs : List Char) : Last key (Record.unit c (chunk target c cs).1) := by
  unfold Record.unit
  split
  · dsimp only [chunk]
    split
    · exact numeric _ _
    dsimp only
    unfold Spec.Tokenizer.read
    split
    · exact chars _
    · exact chars _
    · exact single _
    · have kind : (radix cs).1 ≠ .keyword key := by
        cases cs with
        | nil => exact nofun
        | cons a cs =>
          dsimp only [radix]
          split
          · exact nofun
          split <;> exact nofun
      exact ⟨fun eq => False.elim (kind eq),chars _ Char.toUpper⟩
    · split
      · exact wordEnd notRem notData _ _
      · exact single _
  · exact single _

theorem next (h : Last key xs) (pre : Code) (eq : xs ++ ys = pre ++ Token.keyword key :: zs) :
    zs = ys ∨ ∃ ds, ys = ds ++ Token.keyword key :: zs := by
  induction xs generalizing pre with
  | nil => exact .inr ⟨pre,eq⟩
  | cons t xs ih =>
    cases pre with
    | nil =>
      obtain ⟨e,tail⟩ := List.cons.inj eq
      rw [h.1 e] at tail
      exact .inl tail.symm
    | cons a pre => exact ih h.2 pre (List.cons.inj eq).2

theorem following (notRem : key ≠ .rem) (notData : key ≠ .data)
    {k : Nat} (legal : Text cs) (pre : Code)
    (eq : Record.pack k target cs = pre ++ Token.keyword key :: xs) : Aligned xs := by
  induction k generalizing target cs pre with
  | zero => cases pre <;> contradiction
  | succ k ih =>
    cases cs with
    | nil => cases pre <;> contradiction
    | cons d cs =>
      have tail := (Interactive.Entry.Store.chunk_ok legal target).2
      rw [Record.pack] at eq
      rcases next (lexical notRem notData target d cs) pre eq with e | ⟨ds,e⟩
      · exact ⟨_,_,_,tail,e⟩
      · exact ih tail ds e

end KeywordEnd

theorem afterKeyword {key : Keyword} {r : Fragment} {xs : Code}
    (start : normalized r = .keyword key :: xs)
    (notRem : key ≠ .rem := by decide) (notData : key ≠ .data := by decide) : Aligned xs := by
  have suf := (show List.IsSuffix (normalized r) r.encoded.body from List.dropWhile_suffix _).trans r.suffix
  rw [start] at suf
  obtain ⟨pre,eq⟩ := suf
  refine KeywordEnd.following notRem notData (cs := Interactive.Entry.Reader.chars r.origin.text)
    (k := r.origin.text.length) (target := false) ?_ pre eq.symm
  intro d hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
  rw [Interactive.Entry.Store.Printable, Interactive.Entry.Reader.char_code]
  exact r.origin.legal.printable b hb

end GWBasic.Proofs.Text.Expression
