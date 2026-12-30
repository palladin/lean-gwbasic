import Lean.Elab.Term
import GWBasic.Proofs.Text.Loader
import GWBasic.Proofs.Interactive.EntryCode

/-! Index the actual text-mode quotation for local instruction proofs.
The tables come from the elaborator. Layout checks their contents in
the kernel before any instruction proof can use them. -/

namespace GWBasic.Proofs.Text.ImageIndex

open AArch64
open Kraken.AArch64 (Instr)

private def extract : (p : Except String (Machine.Image × Int64)) → p.isOk = true →
    {v // p = .ok v}
  | .error _, h => nomatch h
  | .ok image, _ => ⟨image, rfl⟩

private opaque loaded : {v // Console.image = .ok v} :=
  extract Console.image image_ok

def code := loaded.val.1
def poll := loaded.val.2

theorem linked : Console.image = .ok (code, poll) := loaded.property

elab "textSize%" : term => return Lean.toExpr code.code.size

elab "textPages%" : term => do
  let ops := code.code
  let pages := (List.range ((ops.size + 63) / 64)).map fun i =>
    (ops.extract (64 * i) (64 * i + 64)).toList
  return Lean.toExpr pages

elab "textLabels%" : term => do
  let entries : List (String × Int64) := Interpreter.textCode.filterMap fun d => do
    let .label name := d | none
    return (name, ← code.labels.label? name)
  return Lean.toExpr entries

elab "textPorts%" : term => do
  let sites : List Int64 := Port.all.filterMap fun p => code.labels.label? p.label
  return Lean.toExpr sites

elab "textPoll%" : term => return Lean.toExpr poll

abbrev codeSize : Nat := textSize%

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
def pages : List (List Instr) := textPages%

set_option maxRecDepth 65536 in
def labels : List (String × Int64) := textLabels%

def ports := Std.TreeMap.ofList (textPorts%.zip Port.all)
def pollPC : Int64 := textPoll%

def atIndex (i : Nat) : Option Instr :=
  pages[i / 64]?.bind (fun page => page[i % 64]?)

set_option maxHeartbeats 2500000 in
theorem flatten_lookup (i : Nat) : pages.flatten[i]? = atIndex i :=
  Interactive.Image.lookup (by decide +kernel) i

end GWBasic.Proofs.Text.ImageIndex
