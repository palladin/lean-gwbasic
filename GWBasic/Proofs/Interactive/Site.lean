import GWBasic.AArch64.Checked
import Lean.Elab.Term

/-! A site is a Kraken label, optionally followed by a byte offset.
For example, L.atom_4 is the instruction immediately after L.atom.
All addresses are resolved at elaboration. The generated theorems
still have to prove the instruction and its targets against the linked image. -/

namespace GWBasic.Proofs.Interactive.Entry

open Lean GWBasic.AArch64

elab "linkedSize%" : term => return toExpr program.code.size

abbrev codeSize : Nat := linkedSize%

namespace Site

def resolveIn (image : Machine.Image) (id : Name) : Except String Nat := do
  let .str (.str .anonymous "L") label := id | throw s!"Expected L.label, got {id}"
  if let some pc := image.labels.label? label then return pc.toInt.toNat
  let parts := label.splitOn "_"
  let some offset := parts.getLast?.bind String.toNat? | throw s!"Unknown label {label}"
  let base := String.intercalate "_" parts.dropLast
  let some pc := image.labels.label? base | throw s!"Unknown label {base}"
  let addr := pc.toInt.toNat + offset
  unless offset % 4 == 0 && addr / 4 < image.code.size do throw s!"Invalid instruction {label}"
  return addr

def resolve := resolveIn program

def number (id : Ident) : MacroM (TSyntax `num) := do
  match resolve id.getId.eraseMacroScopes with
  | .ok pc => return Syntax.mkNumLit (toString pc)
  | .error msg => Macro.throwErrorAt id msg

macro:max "pc%" id:ident : term => do
  let n ← number id
  `($n:num)

macro:max "step%" id:ident : term => do
  let .str (.str ns "L") label := id.getId.eraseMacroScopes
    | Macro.throwErrorAt id "Expected an instruction label"
  let n ← number (mkIdentFrom id (.str `L label))
  return mkIdent (.str ns s!"at{n.getNat}")

end Site
end GWBasic.Proofs.Interactive.Entry
