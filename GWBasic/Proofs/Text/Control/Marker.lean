import GWBasic.Proofs.Text.Screen.Mode
import GWBasic.Proofs.Text.Control.Tail

/-! Enter a statement with a unique extended keyword. Recover the
source name and the exact boundary of the argument stream. -/

namespace GWBasic.Proofs.Text.Control

open Interactive
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (handler body normalized Handler route Fragment)
open Screen (mark Aligned)
open Spec (Code Token)

theorem markerStart {r : Fragment} {k : Handler} (ok : CodeOK r.encoded.body)
    (start : handler (body r) = k) (b : UInt8)
    (unique : ∀ a : UInt8, (if a = 0 ∨ a = 39 then Handler.endLine else route a) = k → a = b
        := by decide +kernel)
    (other : ∀ kw, keywordByte kw ≠ b := by intro kw; cases kw <;> decide +kernel)
    (large : 126 < b.toNat := by decide) :
    ∃ xs, normalized r = mark b :: xs ∧ Tokens xs ∧ Aligned xs := by
  have a := Tail.start ok
  have byte : Entry.Flow.head (normalized r) = b := by
    rw [Statement.physical ok] at start
    exact unique _ start
  cases eq : normalized r with
  | nil => rw [eq] at byte;change 0 = b at byte;subst b;contradiction
  | cons t xs =>
    rw [eq] at a byte
    rw [Entry.Flow.head_cons] at byte
    have same : t = mark b := by
      cases t with
      | keyword kw => exact False.elim (other kw byte)
      | char d =>
        have code := Statement.char_code a.ok
        change d.toNat.toUInt8 = b at byte
        rw [byte] at code
        exact (congrArg Token.char code).symm
      | numeric v =>
        subst b
        cases v <;> simp [Entry.Store.tag,tokenBytes,Spec.Value.kind] at large
      | _ => subst b;contradiction
    subst t
    exact ⟨xs,rfl,a.toTokens.tail,Screen.afterMarker eq (by rw [Entry.Reader.char_code];exact large)⟩

end GWBasic.Proofs.Text.Control
