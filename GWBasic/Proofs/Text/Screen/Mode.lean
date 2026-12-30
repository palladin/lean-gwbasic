import GWBasic.Proofs.Text.Screen.Names
import GWBasic.Proofs.Text.Control.Keyword

/-! The two legal modes for KEY and their encodings. The equivalence
is for the whole argument stream, including malformed arguments. -/

namespace GWBasic.Proofs.Text.Screen

open Interactive
open Interactive.Entry.Store (Text CodeOK)
open Interactive.Entry.Flow (splitArgs split_cons split_spaces head packed)
open Spec (Code Token wordChar identifier spaces)
open Spec.Tokenizer
open Statement (Fragment normalized spelling separated)
open Record (unpack unit)

variable {xs ys : Code} {cs : List Char} {c : Char} {target : Bool} {k : Nat}

open Control (Tokens)
open Statement (handler body route Handler)
open Interactive.Entry.Store.Extended (CodeOK)

def modeByte (onBar : Bool) : UInt8 := if onBar then 152 else 151
def modeName (onBar : Bool) := if onBar then "ON" else "OFF"
def mark (b : UInt8) := Token.char (Char.ofNat b.toNat)

theorem keyStart {r : Fragment} (ok : Interactive.Entry.Store.Extended.CodeOK r.encoded.body)
    (start : handler (body r) = .key) :
    ∃ xs, normalized r = mark 150 :: xs ∧ Tokens xs ∧ Aligned xs := by
  have tokens : Tokens (normalized r) :=
    ⟨ok.sub (List.dropWhile_subset _),((Statement.valid r.origin).sub r.suffix.subset).sub (List.dropWhile_subset _)⟩
  rw [Statement.physical ok] at start
  cases eq : normalized r with
  | nil => rw [eq] at start;contradiction
  | cons t xs =>
    rw [eq] at start tokens
    have same : t = mark 150 := by
      simp only [handler,Statement.first_token] at start
      cases t with
      | keyword k => cases k <;> contradiction
      | char d =>
        have all : ∀ b : UInt8, (if b = 0 ∨ b = 39 then Handler.endLine else route b) = .key →
            b = 150 := by decide +kernel
        have code := Statement.char_code tokens.ok
        rw [all d.toNat.toUInt8 start] at code
        exact (congrArg Token.char code).symm
      | numeric v => cases v <;> contradiction
      | _ => contradiction
    subst t
    exact ⟨xs,rfl,tokens.tail,afterMarker eq (by decide)⟩

theorem modeStart (a : Tokens xs) {onBar : Bool} (h : head xs = modeByte onBar) :
    ∃ ys, xs = mark (modeByte onBar) :: ys := by
  cases xs with
  | nil => cases onBar <;> contradiction
  | cons t xs =>
    refine ⟨xs,?_⟩
    rw [head,packed,Statement.first_token] at h
    cases t with
    | keyword k => cases k <;> cases onBar <;> contradiction
    | char d =>
      have code := Statement.char_code a.ok
      change d.toNat.toUInt8 = modeByte onBar at h
      rw [h] at code
      rw [←code];rfl
    | numeric v =>
      cases v <;> cases onBar <;>
        simp [Interactive.Entry.Store.Extended.tag, modeByte,tokenBytes,Spec.Value.kind] at h
    | _ => cases onBar <;> contradiction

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
