import GWBasic.Proofs.Interactive.Tests
import GWBasic.Proofs.Text.ScanRegion

namespace GWBasic.Proofs.Interactive.Entry.Scan

open AArch64

namespace Extended.Test

abbrev Chain := GWBasic.Proofs.Interactive.Entry.Test.Checks exec

theorem Chain.run {r pc exitPC cs} (chain : Chain r exitPC pc cs) (s : CPU.State) (gas : Nat) :
    ∃ (g : Nat) (t : CPU.State), gas ≤ g ∧ Frame s t [] ∧
      exec (gas + cs.length * 2) pc s = exec g (Test.select exitPC (s.get r) cs) t :=
  chain.runSegment s gas

end Extended.Test

open Lean Elab Tactic in
elab "scan_chain " lo:ident " to " hi:ident : tactic => do
  unless (`GWBasic.Proofs.Interactive.Entry.Scan.Extended).isPrefixOf (← getCurrNamespace) do
    evalTactic (← `(tactic| test_chain $lo:ident to $hi:ident))
    return
  let start ← ofExcept (Text.Block.address lo)
  let stop ← ofExcept (Text.Block.address hi)
  unless start ≤ stop && (stop - start) % 8 == 0 do
    throwError "expected a range of CMP/branch pairs"
  for addr in [start : stop : 8] do
    let a := mkIdent s!"textAt{addr}".toName
    let b := mkIdent s!"textAt{addr+4}".toName
    let next := Syntax.mkNumLit (toString (addr+8))
    evalTactic (← `(tactic| (
      refine Test.Checks.cons (next := $next) ?_ ?_
      · intro gas s
        rw [Extended.more ($a _), Extended.more ($b _)]
        rfl)))
  evalTactic (← `(tactic| exact .nil))

open Lean Elab Tactic Parser.Tactic in
elab "scan_pc " lo:ident " .. " hi:ident : tactic => do
  unless (`GWBasic.Proofs.Interactive.Entry.Scan.Extended).isPrefixOf (← getCurrNamespace) do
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

end GWBasic.Proofs.Interactive.Entry.Scan
