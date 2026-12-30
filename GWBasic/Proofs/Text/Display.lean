import GWBasic.Proofs.Text.Message
import GWBasic.Proofs.Text.ScanRegion
import GWBasic.Proofs.Interactive.Display.Trace

/-! The shared decimal printer has no memory effects. In the text
image the trace is an ordinary output path to the next control point. -/

namespace GWBasic.Proofs.Interactive.Entry.Display

namespace Extended

open Core AArch64
open GWBasic.Proofs.Interactive.Entry.Extended.Diagnostic (region)

noncomputable abbrev segment := Text.Block.exec region

theorem internal {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel)
    (low : Text.Block.Kept region s t := by intro i hi; rfl) :
    segment (gas+1) pc s = segment gas dst t := Text.Block.more h inside low

namespace Trace

def put (b : UInt8) (rest : Text.Block.Trace) : Text.Block.Trace :=
  .impure (.writeByte b) fun _ => rest

abbrev emit (bs : List UInt8) (rest : Text.Block.Trace) := output bs rest

theorem cons (b bs rest) : emit (b :: bs) rest = put b (emit bs rest) := rfl

end Trace

theorem segment_put (s : CPU.State) (gas : Nat) :
    segment (gas+1) textpc%L.device_put s =
      Trace.put (CPU.byte (s.get .X0)) (segment gas (CPU.returnPC s .X30) s) :=
  Text.Block.put s gas (by decide +kernel)

end Extended

namespace ForListing

open AArch64
open Scan.Extended (region)

noncomputable abbrev segment := Scan.Extended.exec

theorem internal {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel) :
    segment (gas+1) pc s = segment gas dst t := Scan.Extended.more h inside

namespace Trace
export Extended.Trace (put emit cons)
end Trace

theorem segment_put (s : CPU.State) (gas : Nat) :
    segment (gas+1) textpc%L.device_put s =
      Trace.put (CPU.byte (s.get .X0)) (segment gas (CPU.returnPC s .X30) s) :=
  Text.Block.put s gas (by decide +kernel)

end ForListing

open Lean Elab Tactic Parser.Tactic in
elab "display_pc " lo:ident " .. " hi:ident : tactic => do
  let listing := (`GWBasic.Proofs.Interactive.Entry.Display.ForListing).isPrefixOf (← getCurrNamespace)
  unless listing || (`GWBasic.Proofs.Interactive.Entry.Display.Extended).isPrefixOf (← getCurrNamespace) do
    evalTactic (← `(tactic| segment_pc $lo:ident .. $hi:ident))
    return
  let start ← ofExcept (GWBasic.Proofs.Text.Block.address lo)
  let stop ← ofExcept (GWBasic.Proofs.Text.Block.address hi)
  unless start ≤ stop do throwError "expected ordered instruction addresses"
  let mut rules := #[]
  for addr in [start : stop+1 : 4] do
    let lemma := mkIdent s!"textAt{addr}".toName
    let step := mkIdent (if listing then `ForListing.internal else `Extended.internal)
    rules := rules.push (← `(rwRule| $step ($lemma _)))
  evalTactic (← `(tactic| rw [$rules,*]))

end GWBasic.Proofs.Interactive.Entry.Display
