import GWBasic.Spec.Source
import GWBasic.Spec.Values
import GWBasic.Core.Limits

namespace GWBasic.Spec

open GWBasic.Core

/-- Sorted, unique numbered lines. Current is the line selected by a
successful edit or LIST, or requested by EDIT. A dot refers to it. -/
structure Workspace where
  lines : List Line := []
  current : Nat := 0
  vars : Values := []
  deriving Repr, DecidableEq

def used (lines : List Line) : Nat :=
  lines.foldl (fun n line => n + 3 + (line.body.map Token.size).sum) 0

/-- Only commit an edit if the resulting listing fits. All successful
edits clear the scalar environment, including replacement and deletion. -/
def Workspace.editWith (w : Workspace) (size : List Line → Nat) (line : Line) :
    Except Diagnostic Workspace := do
  let before := w.lines.takeWhile (·.number < line.number)
  let after := w.lines.drop before.length
  let replace := after.head?.any (·.number == line.number)
  let remove := (spaces line.body).isEmpty
  if remove && !replace then throw .undefinedLine
  let rest := if replace then after.tail else after
  let lines := before ++ if remove then rest else line :: rest
  if size lines > programCapacity.toNat then throw .memory
  return { lines, current := line.number }

def Workspace.edit (w : Workspace) (line : Line) : Except Diagnostic Workspace :=
  w.editWith used line

def Workspace.target (w : Workspace) (n : Nat) : Option (List Line) :=
  match w.lines.dropWhile (·.number < n) with
  | [] => none
  | line :: rest => if line.number == n then some (line :: rest) else none

def Workspace.resolve (w : Workspace) : LineRef → Nat
  | .number n => n
  | .current => w.current

/-- LIST includes both endpoints. An omitted bound leaves that end open. -/
def Workspace.range (w : Workspace) (range : LineRange) : List Line :=
  let first := (range.first.map w.resolve).getD 0
  let last := (range.last.map w.resolve).getD 65529
  w.lines.filter fun line => first ≤ line.number && line.number ≤ last

end GWBasic.Spec
