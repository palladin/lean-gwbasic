import GWBasic.Proofs.Text.Expression.Radix.Span

/-! A hexadecimal or octal tag at a scanner boundary must have come
from an ampersand. Its payload is one contiguous run of digits. -/

namespace GWBasic.Proofs.Text.Expression.Radix

open Interactive
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry.Flow (splitArgs packed head size)
open Interactive.Entry.Flow.Expression.Radix (Base decode range small)
open Statement (Fragment Cursor)
open Spec (Code Token spaces)
open Record (unpack)
open Screen (Aligned)
open Control (Tail Tokens)

variable {r : Fragment} {xs ys : Code} {cs : List Char} {c : Char} {base : Base} {n : Nat}

open Spec.Tokenizer
open Interactive.Entry.Flow.Lexical (taken drop_taken)

def prefixed (base : Base) (t : Token) :=
  (base = .hex ∧ t = .hex) ∨ (base = .octal ∧ t = .octal)

variable {t : Token}

private def Other (code : Code) := ∀ rest, code ≠ t :: rest

private theorem characters (tag : prefixed base t) (cs : List Char) (f : Char → Char := id) :
    Other (t := t) (cs.map fun c => Token.char (f c)) := by
  rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> cases cs <;> exact fun _ => nofun

private theorem number (tag : prefixed base t) (target : Bool) (cs : List Char) :
    Other (t := t) (decimal target cs).1 := by
  dsimp only [decimal,Id.run,pure,Pure.pure]
  generalize digits cs = z
  obtain ⟨ds,ys⟩ := z
  dsimp only
  split
  · exact characters tag _
  rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> split <;> exact fun _ => nofun

private theorem name (tag : prefixed base t) (c : Char) (cs : List Char) :
    Other (t := t) (word c cs).1 := by
  dsimp only [word]
  generalize Spec.Keyword.read _ = kw
  cases kw with
  | some k =>
    rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> cases k <;> exact fun _ => nofun
  | none =>
    dsimp only
    split
    · rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact fun _ => nofun
    · exact characters tag _

private theorem beginPrefix (tag : prefixed base t) (target : Bool) (c : Char) (cs : List Char)
    (other : c ≠ '&') : Other (t := t) (Record.unit c (chunk target c cs).1) := by
  unfold Record.unit
  split
  · dsimp only [chunk]
    split
    · exact number tag _ _
    dsimp only
    unfold Spec.Tokenizer.read
    split
    · exact characters tag _
    · exact characters tag _
    · rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact fun _ => nofun
    · contradiction
    · split
      · exact name tag _ _
      · rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact fun _ => nofun
  · rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact fun _ => nofun

theorem ampersand (tag : prefixed base t) (h : Aligned (t::xs)) :
    ∃ k target cs, Text ('&' :: cs) ∧ t::xs = Record.pack (k+1) target ('&' :: cs) := by
  obtain ⟨k,target,cs,ok,start⟩ := h
  induction k generalizing target cs with
  | zero => contradiction
  | succ k ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      by_cases amp : c = '&'
      · subst c;exact ⟨k,target,cs,ok,start⟩
      have valid := (Interactive.Entry.Store.chunk_ok ok target).2
      have other := beginPrefix tag target c cs amp
      rw [Record.pack] at start
      dsimp only at start
      cases eq : Record.unit c (chunk target c cs).1 with
      | nil =>
        rw [eq,List.nil_append] at start
        exact ih _ _ valid start
      | cons x ts =>
        rw [eq,List.cons_append] at start
        obtain rfl := (List.cons.inj start).1
        exact False.elim (other ts eq)

end GWBasic.Proofs.Text.Expression.Radix
