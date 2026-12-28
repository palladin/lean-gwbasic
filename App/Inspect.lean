import GWBasic.Core.Batch
import GWBasic.Spec.Tokenizer
import GWBasic.Spec.Store
import GWBasic.Proofs.Interactive.Encoding

/-! Inspect the same numbered edits as the file driver, without issuing RUN. -/

namespace GWBasic.Inspect

open Proofs.Interactive

private def lineOf : Spec.Input → Except String Spec.Line
  | .edit line => .ok line
  | .overflow rest => lineOf rest
  | _ => .error "Invalid numbered line"

def listing (source : String) : Except String (List Spec.Line) := do
  let mut w : Spec.Workspace := {}
  for row in ← Core.Batch.read source do
    let line ← lineOf (Spec.parseInput row)
    w ← (w.edit line).mapError fun d => s!"{d.text} in {line.number}"
  return w.lines

private def showToken : Spec.Token → String
  | .keyword k => k.spelling
  | .char c => reprStr c
  | .hex => "&H"
  | .octal => "&O"
  | .numeric v =>
    let kind := match v with
      | .integer _ => "integer"
      | .single _ => "single"
      | .double _ => "double"
    s!"{kind}({v.magnitudeText})"

def tokens (file source : String) : IO Unit := do
  for line in ← IO.ofExcept ((listing source).mapError (s!"{file}: {·}")) do
    IO.println s!"{line.number}    {String.intercalate " " (line.body.map showToken)}"

private def hex (width n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  String.ofList (List.replicate (width - digits.length) '0' ++ digits)

def dump (file source : String) : IO Unit := do
  let lines ← IO.ofExcept ((listing source).mapError (s!"{file}: {·}"))
  IO.println s!"{Spec.used lines} bytes, {lines.length} lines, little-endian"
  let mut address := 1024
  for line in lines do
    let bytes := record line
    let raw := String.intercalate " " (bytes.map fun b => hex 2 b.toNat)
    IO.println s!"0x{hex 4 address}  {raw}    {line.text}"
    address := address + bytes.length

end GWBasic.Inspect
