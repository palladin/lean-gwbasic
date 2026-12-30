import GWBasic.Proofs.Interactive.Control.Stack
import GWBasic.Proofs.Text.Shared

/-! The shared frame routines return to the text interpreter at the
caller of availableFrame, saveCursor or pushFrame. restoreFrame tail
calls readToken. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Stack

open AArch64

namespace Extended

def region : Text.Block.Region where
  cut pc := pc == textpc%L.memoryError || pc == textpc%L.readToken ||
    pc == textpc%L.saveSub_4 || pc == textpc%L.saveSub_20 ||
    pc == textpc%L.saveLimit_4 || pc == textpc%L.saveStride_4 ||
    pc == textpc%L.saveStride_60 || pc == textpc%L.inputCmd_8 ||
    pc == textpc%L.lineTarget_28

noncomputable abbrev exec := Text.Block.exec region

theorem more {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Text.Block.more h inside (fun _ impossible => False.elim impossible)

end Extended

open Lean Elab Tactic Parser.Tactic in
elab "frame_pc " lo:ident " .. " hi:ident : tactic => do
  unless (`GWBasic.Proofs.Interactive.Entry.Flow.Stack.Extended).isPrefixOf (← getCurrNamespace) do
    evalTactic (← `(tactic| execute_pc $lo:ident .. $hi:ident))
    return
  let start ← ofExcept (Text.Block.address lo)
  let stop ← ofExcept (Text.Block.address hi)
  unless start ≤ stop do throwError "expected ordered instruction addresses"
  let mut rules := #[]
  for addr in [start : stop+1 : 4] do
    let lemma := mkIdent s!"textAt{addr}".toName
    rules := rules.push (← `(rwRule| Extended.more ($lemma _)))
  evalTactic (← `(tactic| rw [$rules,*]))

end GWBasic.Proofs.Interactive.Entry.Flow.Stack
