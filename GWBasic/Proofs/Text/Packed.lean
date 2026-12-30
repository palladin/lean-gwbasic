import GWBasic.Proofs.Text.Tests
import GWBasic.Proofs.Interactive.Display.Trace
import GWBasic.Proofs.Interactive.Packed.Alignment

namespace GWBasic.Proofs.Interactive.Entry.Scan

open AArch64

namespace Extended

namespace Packed

export GWBasic.Proofs.Interactive.Entry.Packed (Number Normal Storable lowCount lowCount_width width_size)

namespace Normalize
export GWBasic.Proofs.Interactive.Entry.Packed.Normalize
  (count exponent aligned Top size top fromNat_spec normal magnitude64 top64 divide64 ofNat_succ shift_double below)
end Normalize

end Packed

/-- These subroutines run entirely inside the scanner, where EDIT capture
is inactive. Internal instructions cannot change any output. -/
noncomputable abbrev segment := exec

theorem internal {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel) :
    segment (gas+1) pc s = segment gas dst t := more h inside

theorem segment_exec {gas pc s left dst t} (run : segment gas pc s = segment left dst t) :
    exec gas pc s = exec left dst t := run

end Extended

open Lean Elab Tactic Parser.Tactic in
elab "scan_segment " lo:ident " .. " hi:ident : tactic => do
  unless (`GWBasic.Proofs.Interactive.Entry.Scan.Extended).isPrefixOf (← getCurrNamespace) do
    evalTactic (← `(tactic| segment_pc $lo:ident .. $hi:ident))
    return
  let start ← ofExcept (Text.Block.address lo)
  let stop ← ofExcept (Text.Block.address hi)
  unless start ≤ stop do throwError "expected ordered instruction addresses"
  let mut rules := #[]
  for addr in [start : stop+1 : 4] do
    let lemma := mkIdent s!"textAt{addr}".toName
    rules := rules.push (← `(rwRule| Extended.internal ($lemma _)))
  evalTactic (← `(tactic| rw [$rules,*]))

end GWBasic.Proofs.Interactive.Entry.Scan
