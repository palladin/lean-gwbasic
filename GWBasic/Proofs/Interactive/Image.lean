import Lean.Elab.Term
import GWBasic.AArch64.Checked

/-! A proof-time index of the actual linked quotation. The elaborators
provide candidate data only. Layout.lean checks the entire index against
the loader and proves the lookup equations in Lean. -/

namespace GWBasic.Proofs.Interactive.Image

open GWBasic.AArch64
open Kraken.AArch64 (Instr)

-- Small pages keep kernel reduction of a single lookup independent of
-- the number of instructions preceding the desired code fragment.
elab "linkedPages%" : term => do
  let code := program.code
  let pages := (List.range ((code.size + 63) / 64)).map fun i =>
    (code.extract (64 * i) (64 * i + 64)).toList
  return Lean.toExpr pages

elab "linkedLabels%" : term => do
  let labels : List (String × Int64) := Interpreter.code.filterMap fun d => do
    let .label name := d | none
    return (name, ← program.labels.label? name)
  return Lean.toExpr labels

elab "deviceSites%" : term => do
  let pcs : List Int64 := Port.all.filterMap fun p => program.labels.label? p.label
  return Lean.toExpr pcs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
def pages : List (List Instr) := linkedPages%

set_option maxRecDepth 32768 in
def labels : List (String × Int64) := linkedLabels%

def ports := Std.TreeMap.ofList (deviceSites%.zip Port.all)

def atIndex (i : Nat) : Option Instr :=
  pages[i / 64]?.bind (fun page => page[i % 64]?)

def goodPages : List (List Instr) → Bool
  | [] => true
  | [x] => decide (x.length ≤ 64)
  | x :: y :: ys => x.length == 64 && goodPages (y :: ys)

end GWBasic.Proofs.Interactive.Image
