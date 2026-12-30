import GWBasic.Proofs.Text.Listing.Layout
import GWBasic.Proofs.Text.Control.Tokens

/-! A text word has been compressed into one byte. Its suffix always
starts in code mode. This is the fact the space test needs, since it
recognizes uppercase letters but not lowercase letters in comments. -/

namespace GWBasic.Proofs.Text.Listing

open Interactive.Entry (Reader.chars)
open Interactive.Entry.Flow
open Interactive.Entry.Store (CodeOK Text Printable)
open Spec (Code Token)
open Record (unpack unpackToken)
open Control (Tokens)

variable {xs ys : Code} {t : Token} {mode : ContextMode} {cs : List Char}

def After : Code → Prop
  | [] => True
  | .char c :: xs => (126 < c.toNat → Interactive.Entry.Flow.Lexical.notLower (unpack xs)) ∧ After xs
  | _ :: xs => After xs

theorem After.tail (h : After (t :: xs)) : After xs := by
  cases t with
  | char => exact h.2
  | _ => exact h

theorem After.plain (ok : CodeOK xs) (h : After ys) : After (xs ++ ys) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [List.cons_append]
    specialize ih ok.tail
    cases x with
    | char c =>
      exact ⟨fun lt => False.elim (Nat.not_lt.mpr (ok c (by simp)).2 lt),ih⟩
    | _ => exact ih

theorem after_pack (fuel : Nat) (target : Bool) (ok : Text cs) :
    After (Record.pack fuel target cs) := by
  induction fuel generalizing cs target with
  | zero => trivial
  | succ k ih =>
    cases cs with
    | nil => trivial
    | cons c cs =>
      obtain ⟨first,tail⟩ := Interactive.Entry.Store.chunk_ok ok target
      rw [Record.pack]
      dsimp only
      unfold Record.unit
      split
      · exact After.plain first (ih _ tail)
      · rw [List.singleton_append]
        refine ⟨fun _ => ?_,ih _ tail⟩
        rw [Record.pack_inverse _ _ tail]
        exact (Interactive.Entry.Flow.Lexical.loop _ _ _ Spec.textKeywords).shape.upper

theorem after_row (r : Row) : After r.encoded.body := by
  apply after_pack
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  rw [Printable, Interactive.Entry.Reader.char_code]
  exact r.legal.printable b hb

private theorem drop_shape (h : Shape mode (xs ++ ys)) : ∃ a, Shape a ys := by
  induction xs generalizing mode with
  | nil => exact ⟨_,h⟩
  | cons x xs ih => exact ih h.step

theorem tail_shape (h : Shape mode (unpack (t :: xs))) : ∃ a, Shape a (unpack xs) :=
  drop_shape (xs := unpackToken t) h

theorem cost (ok : Tokens (t :: xs)) :
    tokenWeight t + weight (unpack xs) ≤ weight (unpack (t :: xs)) := by
  change _ ≤ weight (unpackToken t ++ unpack xs)
  rw [Interactive.Entry.Flow.weight_append]
  apply Nat.add_le_add_right
  cases t with
  | char c =>
    obtain ⟨a,as,eq,_⟩ := Statement.expanded_head ok.ok
    rw [eq]
    exact Nat.le_trans (show 1 ≤ (a :: as).length by simp) (length_le_weight _)
  | _ => exact Nat.le_refl _

theorem first (ok : Tokens xs) : (layout xs).head? = (unpack xs).head? := by
  cases xs with
  | nil => rfl
  | cons t xs =>
    change (put t (layout xs)).head? = (unpackToken t ++ unpack xs).head?
    cases t with
    | char c =>
      obtain ⟨a,as,eq,_⟩ := Statement.expanded_head ok.ok
      change Record.expandByte c = a :: as at eq
      by_cases low : c.toNat ≤ 126
      · simp [put,low,unpackToken,Record.expandByte]
      · simp only [put, low, ↓reduceIte, unpackToken, eq]
        split <;> rfl
    | _ => rfl

end GWBasic.Proofs.Text.Listing
