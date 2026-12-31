import GWBasic.Proofs.Text.Control.Marker
import GWBasic.Proofs.Text.Control.Keyword

/-! The two legal modes for KEY and their encodings. The equivalence
is for the whole argument stream, including malformed arguments. -/

namespace GWBasic.Proofs.Text.Screen

open Interactive
open Interactive.Entry.Flow (splitArgs head)
open Spec (Code)
open Statement (Fragment normalized handler body)
open Control (Tokens)
open Record (unpack)

variable {xs ys : Code}

def modeByte (onBar : Bool) : UInt8 := if onBar then 152 else 151
def modeName (onBar : Bool) := if onBar then "ON" else "OFF"

theorem keyStart {r : Fragment} (ok : Interactive.Entry.Store.Extended.CodeOK r.encoded.body)
    (start : handler (body r) = .key) :
    ∃ xs, normalized r = mark 150 :: xs ∧ Tokens xs ∧ Aligned xs :=
  Control.markerStart ok start 150

theorem modeStart (a : Tokens xs) {onBar : Bool} (h : head xs = modeByte onBar) :
    ∃ ys, xs = mark (modeByte onBar) :: ys :=
  a.character h (by intro kw; cases kw <;> cases onBar <;> decide) (by cases onBar <;> decide)

theorem readMode {onBar : Bool} (a : Aligned (mark (modeByte onBar) :: ys)) :
    named (mark (modeByte onBar) :: ys) = (modeName onBar,(splitArgs (unpack ys)).1) := by
  obtain ⟨k,target,cs,ok,h⟩ := a
  have sep := Statement.packed_names k target ok [] (Char.ofNat (modeByte onBar).toNat)
    ys h.symm (by cases onBar <;> decide)
  cases onBar
  · exact readSpelling (ds := "OFF".toList) (by decide) sep
  · exact readSpelling (ds := "ON".toList) (by decide) sep

theorem mode_iff (a : Tokens xs) (aligned : Aligned xs) (onBar : Bool) :
    (named xs).1 = modeName onBar ↔ head xs = modeByte onBar := by
  constructor
  · intro name
    obtain ⟨ys,rfl⟩ := compressed (b := modeByte onBar) aligned
      (by cases onBar <;> decide) (by cases onBar <;> decide) name
    cases onBar <;> rfl
  · intro hd
    obtain ⟨ys,rfl⟩ := modeStart a hd
    rw [readMode aligned]

end GWBasic.Proofs.Text.Screen
