import GWBasic.Proofs.Interactive.Listing.Reference

/-! States of the LIST argument parser, with the delimiter left in
the machine cursor. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)

open Spec.Parser (lineRange lineRef)

namespace Listing

abbrev Result := Except Spec.Diagnostic LineRange

def finish (r : LineRange) (args : Code) : Result :=
  if args = [] then .ok r else .error .syntaxError

def readHigh (a : Option LineRef) (args : Code) : Result :=
  if args = [] then .ok {first := a}
  else match lineRef args with
    | none => .error .syntaxError
    | some (b, rest) => finish ⟨a, some b⟩ rest

def readTail (a : Option LineRef) (args : Code) : Result :=
  match args with
  | .char '-' :: tail => readHigh a (spaces tail)
  | _ => finish ⟨a, a⟩ args

def readLow (args : Code) : Result :=
  match lineRef args with
  | none => .error .syntaxError
  | some (a, rest) => readTail (some a) rest

def respond (s : Spec.State) (loc : Option Nat) : Result → Spec.Response
  | .error d => Spec.report .terminal s loc d
  | .ok r => Spec.listLines .terminal s loc (s.work.range r)

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

theorem parser (start : Spec.Parser.skipSeparators p.body = .keyword .list :: xs) :
    Spec.execute .terminal s p =
      respond s p.line (lineRange (splitArgs (spaces xs)).1) := by
  rw [Spec.execute, parse_command start (by decide), Spec.Parser.command]
  cases lineRange (splitArgs (spaces xs)).1 <;> rfl

theorem dash (ok : Store.CodeOK xs) :
    head xs = 45 ↔ begins (.char '-') (splitArgs xs).1 :=
  split_begins (b := 45) ok (by decide) (by decide) (by decide) (by decide)

theorem noDash {a : Option LineRef} (no : ¬begins (.char '-') xs) :
    readTail a xs = finish ⟨a, a⟩ xs := by
  rw [readTail]
  exact fun tail h => no ⟨tail, h⟩

private def parsedHigh (a : Option LineRef) (tail : Code) : Result := do
  if tail.isEmpty then return {first := a}
  let some (last, []) := lineRef tail | throw .syntaxError
  return {first := a, last := some last}

private theorem high_eq (a : Option LineRef) (tail : Code) : parsedHigh a tail = readHigh a tail := by
  unfold readHigh parsedHigh
  by_cases empty : tail = []
  · subst tail; rfl
  rw [ite_eq_right empty, ite_eq_right (by simpa using empty)]
  cases lineRef tail with
  | none => rfl
  | some pair =>
    obtain ⟨b, ys⟩ := pair
    cases ys <;> rfl

theorem minus (ys : Code) :
    lineRange (.char '-' :: ys) = readHigh none (spaces ys) :=
  high_eq _ _

private def parsedTail (a : Option LineRef) (args : Code) : Result :=
  match args with
  | [] => .ok ⟨a, a⟩
  | .char '-' :: tail => parsedHigh a (spaces tail)
  | _ => .error .syntaxError

private theorem tail_eq (a : Option LineRef) (args : Code) : parsedTail a args = readTail a args := by
  cases args with
  | nil => rfl
  | cons x args =>
    by_cases sep : x = .char '-'
    · subst x; exact high_eq _ _
    simp [readTail, parsedTail, finish, sep]

theorem startLow (nonempty : xs ≠ []) (no : ¬begins (.char '-') xs) :
    lineRange xs = readLow xs := by
  unfold lineRange readLow
  rw [ite_eq_right (by simpa using nonempty)]
  split
  · exact (no ⟨_, rfl⟩).elim
  · cases lineRef xs with
    | none => rfl
    | some pair =>
      obtain ⟨a, rest⟩ := pair
      exact tail_eq (some a) rest

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
