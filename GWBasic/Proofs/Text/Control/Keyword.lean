import GWBasic.Proofs.Text.Control.Tokens

/-! Recover the source keyword for handlers with a unique single-byte tag.
The same reasoning applies to direct lines and stored line fragments. -/

namespace GWBasic.Proofs.Text.Control

open Interactive
open Interactive.Entry.Store.Extended (CodeOK)
open Statement
open Spec (Keyword)

def keyword : Handler → Option Keyword
  | .print => some .print
  | .goTo => some .goTo
  | .run => some .run
  | .list => some .list
  | .new => some .new
  | .edit => some .edit
  | .cls => some .cls
  | .finish => some .finish
  | .stop => some .stop
  | .data => some .data
  | .letVar => some .letVar
  | .system => some .system
  | .forLoop => some .forLoop
  | .nextLoop => some .nextLoop
  | .input => some .input
  | .branch => some .branch
  | .goSub => some .goSub
  | .returnSub => some .returnSub
  | _ => none

theorem starts {r : Fragment} {k : Keyword} {dst : Handler}
    (ok : CodeOK r.encoded.body) (h : handler (body r) = dst) (key : keyword dst = some k := by rfl) :
    ∃ xs, normalized r = .keyword k :: xs ∧ Tokens xs := by
  have tokens : Tokens (normalized r) :=
    ⟨ok.sub (List.dropWhile_subset _),((valid r.origin).sub r.suffix.subset).sub (List.dropWhile_subset _)⟩
  rw [← h,physical ok] at key
  cases eq : normalized r with
  | nil => rw [eq] at key;contradiction
  | cons t xs =>
    rw [eq] at key tokens
    refine ⟨xs,?_,tokens.tail⟩
    simp only [handler,first_token] at key
    cases t with
    | keyword v => cases v <;> first | contradiction | rw [← Option.some.inj key]
    | char c =>
      have no : ∀ b : UInt8, (b.toNat ≤ 126 ∨ marker b) →
          keyword (if b = 0 ∨ b = 39 then Handler.endLine else route b) = none := by decide +kernel
      have same := Interactive.Entry.Store.Extended.printable_byte (tokens.ok c (by simp))
      have bad := no c.toNat.toUInt8 ((tokens.known c (by simp)).imp_left (by rw [same]; exact id))
      cases bad.symm.trans key
    | numeric v => cases v <;> contradiction
    | _ => contradiction

end GWBasic.Proofs.Text.Control
