import GWBasic.Core.ProgramFile
import GWBasic.Spec.TextStorage

namespace GWBasic.Spec.Files

open Core ProgramFile

private def spaces (xs : List Char) := xs.dropWhile (· == ' ')

/-- Direct commands take a quoted filename. Like the line editor, an
unterminated final string extends to end of line. SAVE accepts ,A. -/
def parse (line : List UInt8) : Command := Id.run do
  let input := spaces (line.map (Char.ofNat ·.toNat))
  let word := (String.ofList (input.take 4)).toUpper
  if word != "LOAD" && word != "SAVE" then return .ordinary
  let rest := input.drop 4
  match rest with
  | [] => return .missing
  | ' ' :: _ | '"' :: _ => pure ()
  | _ => return .ordinary
  match spaces rest with
  | [] => return .missing
  | '"' :: chars =>
    let name := chars.takeWhile (· != '"')
    let tail := spaces (chars.drop (name.length + 1))
    if !tail.isEmpty then
      if word != "SAVE" then return .syntax
      let ',' :: more := tail | return .syntax
      let a :: after := spaces more | return .syntax
      if a.toUpper != 'A' || !(spaces after).isEmpty then return .syntax
    if name.isEmpty then return .badName
    return if word == "LOAD" then .load (String.ofList name) else .save (String.ofList name)
  | _ => return .syntax

def listing (w : Workspace) : String :=
  String.join (w.lines.map fun line => line.text ++ "\r\n")

/-- A file discards literal warnings. Only a numbered edit may change
the workspace. -/
def edit (w : Workspace) : Input → Except Diagnostic Workspace
  | .edit line => w.editWith textUsed line
  | .overflow rest => edit w rest
  | _ => .error .syntaxError

/-- Start with an empty workspace, using the normal typed line scanner
and the same replacement and deletion rules as numbered prompt input. -/
def load (lines : Batch.Rows) : Except Diagnostic Workspace :=
  lines.foldlM (fun w line => edit w (parseInput line textKeywords)) {}

end GWBasic.Spec.Files
