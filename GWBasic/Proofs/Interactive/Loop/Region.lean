import GWBasic.Proofs.Text.Control.Path
import GWBasic.Proofs.Interactive.Control.Stack

/-! Shared FOR and NEXT instructions use the text path semantics when
the same proof is checked against the text-mode quotation. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

namespace Extended

abbrev Cursor (last : Nat) (xs : Spec.Code) := Text.Statement.Cursor last (packed xs)

export Text.Control.Path (more exec)

end Extended

/- Variable-length branches stop at the next subroutine boundary.
Their unused instruction budget becomes available to the caller. -/
namespace TestBranch

-- The limit load stops where the direction test begins.
def region : Text.Block.Region where
  cut pc := pc == textpc%L.compareValues ||
    pc == textpc%L.increment || pc == textpc%L.loopResult_20 || pc == textpc%L.resumeFrame

noncomputable abbrev exec := Text.Block.exec region

theorem more {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Text.Block.more h inside (fun _ impossible => False.elim impossible)

namespace Operands

def region : Text.Block.Region where
  cut pc := pc == textpc%L.loopDirection

noncomputable abbrev exec := Text.Block.exec region

theorem more {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Text.Block.more h inside (fun _ impossible => False.elim impossible)

end Operands
end TestBranch

open Lean Elab Tactic Parser.Tactic in
elab "loop_pc " lo:ident " .. " hi:ident : tactic => do
  let ns ← getCurrNamespace
  unless (`GWBasic.Proofs.Interactive.Entry.Flow.Loop.Extended).isPrefixOf ns ||
      (`GWBasic.Proofs.Interactive.Entry.Flow.Loop.TestBranch).isPrefixOf ns do
    evalTactic (← `(tactic| execute_pc $lo:ident .. $hi:ident))
    return
  let start ← ofExcept (Text.Block.address lo)
  let stop ← ofExcept (Text.Block.address hi)
  unless start ≤ stop do throwError "expected ordered instruction addresses"
  let mut rules := #[]
  for addr in [start : stop+1 : 4] do
    let lemma := mkIdent s!"textAt{addr}".toName
    let step := mkIdent `more
    rules := rules.push (← `(rwRule| $step ($lemma _)))
  evalTactic (← `(tactic| rw [$rules,*]))

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
