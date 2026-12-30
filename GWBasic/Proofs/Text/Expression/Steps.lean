import GWBasic.Proofs.Text.Expression.Path

/-! Compose straight-line paths from kernel-checked steps at consecutive instruction addresses. -/

namespace GWBasic.Proofs.Text.Expression

open AArch64 Interactive

variable {s t : CPU.State} {pc dst : Int64} {cost : Nat}

theorem extendStep {next : Int64} {z : CPU.State} (p : Path cost pc s dst t)
    (step : Block.atInstruction dst t = .ok (.internal,Interactive.Entry.located next z))
    (ok : dst ≠ ImageIndex.pollPC := by decide +kernel) : Path (cost+1) pc s next z :=
  p.add (.step step ok)

open Lean in
macro "steps% " lo:ident " .. " hi:ident " from " s:term:max : term => do
  let .ok first := Block.address lo | Macro.throwErrorAt lo "Unknown instruction"
  let .ok last := Block.address hi | Macro.throwErrorAt hi "Unknown instruction"
  unless first ≤ last && (last-first) % 4 == 0 do Macro.throwError "Expected increasing instruction addresses"
  let mut path ← `(Path.step ($(mkIdent s!"textAt{first}".toName) $s))
  for pc in [first+4:last+1:4] do
    path ← `(extendStep $path ($(mkIdent s!"textAt{pc}".toName) _))
  return path

end GWBasic.Proofs.Text.Expression
