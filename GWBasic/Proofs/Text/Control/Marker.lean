import GWBasic.Proofs.Text.Screen.Names
import GWBasic.Proofs.Text.Control.Tail

/-! A packed character byte is distinct from a keyword or numeric token.
For extended names we also recover the arguments and continuation of the
source statement, including any commands after a colon. -/

namespace GWBasic.Proofs.Text

open Interactive
open Entry.Flow (Shape head splitArgs split_spaces)
open Entry.Store.Extended (CodeOK)
open Statement (Command Fragment normalized spelling handler body Handler route)
open Control (Tail Tokens)
open Screen (Aligned)
open Spec (Code Token spaces)
open Record (expandByte unpack)

def Screen.mark (b : UInt8) := Token.char (Char.ofNat b.toNat)

open Screen (mark)

variable {w : Spec.Workspace} {env : Runtime} {r : Fragment} {xs : Code} {b : UInt8}

/-- A byte above the numeric tags that is not a keyword must be a character. -/
theorem Control.Tokens.character (a : Tokens xs) (hit : head xs = b)
    (other : ∀ kw, keywordByte kw ≠ b := by intro kw; cases kw <;> decide)
    (large : 32 ≤ b.toNat := by decide) : ∃ ys, xs = mark b :: ys := by
  cases xs with
  | nil => change 0 = b at hit; subst b; contradiction
  | cons t xs =>
    rw [Entry.Flow.head_cons] at hit
    refine ⟨xs, congrArg (· :: xs) ?_⟩
    cases t with
    | keyword kw => exact False.elim (other kw hit)
    | char d =>
      have code := Statement.char_code a.ok
      change d.toNat.toUInt8 = b at hit
      rw [hit] at code
      exact (congrArg Token.char code).symm
    | numeric v =>
      subst b
      cases v <;> simp [Entry.Store.tag, tokenBytes, Spec.Value.kind] at large
    | _ => subst b; contradiction

theorem Control.markerStart {r : Fragment} {k : Handler} (ok : CodeOK r.encoded.body)
    (start : handler (body r) = k) (b : UInt8)
    (unique : ∀ a : UInt8, (if a = 0 ∨ a = 39 then Handler.endLine else route a) = k → a = b
        := by decide +kernel)
    (other : ∀ kw, keywordByte kw ≠ b := by intro kw; cases kw <;> decide +kernel)
    (large : 126 < b.toNat := by decide) :
    ∃ xs, normalized r = mark b :: xs ∧ Tokens xs ∧ Aligned xs := by
  rw [Statement.physical ok] at start
  have tokens := (Tail.start ok).toTokens
  obtain ⟨xs, first⟩ := tokens.character (b := b) (unique _ start) other (by omega)
  rw [first] at tokens
  exact ⟨xs, first, tokens.tail, Screen.afterMarker first (by rw [Entry.Reader.char_code]; exact large)⟩

/-- A packed name ends at the same identifier boundary in the source.
The first statement may be followed by more commands on the same line. -/
theorem Statement.Command.readName (cmd : Command w env) (name : String)
    (start : normalized cmd.row = mark b :: xs) (a : Tokens xs)
    (large : 126 < (Char.ofNat b.toNat).toNat := by decide)
    (letters : ∀ c ∈ name.toList, Spec.wordChar c := by decide)
    (split : ∀ ys, Spec.Parser.splitStatement (expandByte (Char.ofNat b.toNat) ++ ys) =
      (spelling name ++ (splitArgs ys).1, (splitArgs ys).2) := by intro; rfl) :
    Spec.Parser.splitStatement (Spec.Parser.skipSeparators cmd.row.source.body) =
      (spelling name ++ (splitArgs (unpack xs)).1, (splitArgs (unpack (spaces xs))).2) ∧
    Spec.identifier (spelling name ++ (splitArgs (unpack xs)).1) =
      (name, (splitArgs (unpack xs)).1) ∧
    spaces (splitArgs (unpack xs)).1 = (splitArgs (unpack (spaces xs))).1 := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body =
    expandByte (Char.ofNat b.toNat) ++ unpack xs at parsed
  rw [parsed, split, ← a.source, split_spaces]
  have read := Statement.spelled letters (Statement.identifier_edge start large).split
  rw [String.ofList_toList] at read
  exact ⟨rfl, read, rfl⟩

private theorem afterPrefix {mode : Entry.Flow.ContextMode} {pre : Code}
    (h : Shape mode (pre ++ xs)) : Shape (pre.foldl Entry.Flow.Lexical.stepMode mode) xs := by
  induction pre generalizing mode with
  | nil => exact h
  | cons t ts ih => exact ih h.step

/-- All characters of an extended keyword leave the scanner in code mode. -/
theorem Control.Tail.afterMarker (h : Tail r (mark b :: xs))
    (plain : (expandByte (Char.ofNat b.toNat)).foldl Entry.Flow.Lexical.stepMode .code = .code
      := by rfl) : Tail r xs := by
  apply h.drop
  rw [← plain]
  exact afterPrefix (pre := expandByte (Char.ofNat b.toNat)) h.shape

end GWBasic.Proofs.Text
