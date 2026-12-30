import GWBasic.Proofs.Text.Shared
import GWBasic.Proofs.Interactive.Tests

/-! The shared answer filter ends at a retry or the start of tokenization.
The same proofs check both linked copies of its instruction sequence. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open Core AArch64

abbrev Outcome := Cycle Model.State

namespace Extended

abbrev Outcome := Text.Block.Trace

def region : Text.Block.Region where
  cut pc := pc == textpc%L.redoInput || pc == textpc%L.scanPlain

noncomputable abbrev exec := Text.Block.exec region

theorem more {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Text.Block.more h inside (fun _ impossible => False.elim impossible)

end Extended

open Lean Elab Tactic Parser.Tactic

private def extended : TacticM Bool := do
  return (`GWBasic.Proofs.Interactive.Entry.Flow.Input.Extended).isPrefixOf (← getCurrNamespace)

private def location (id : Ident) : TacticM Nat := do
  if ← extended then ofExcept (Text.Block.address id) else ofExcept (Site.resolve id.getId.eraseMacroScopes)

private def instruction (addr : Nat) : TacticM Ident := do
  let name := if ← extended then "textAt" else "at"
  return mkIdent (name ++ toString addr).toName

elab "input_pc " lo:ident " .. " hi:ident : tactic => do
  let first ← location lo
  let last ← location hi
  unless first ≤ last do throwError "expected ordered instructions"
  let mut rules := #[]
  for addr in [first : last+1 : 4] do
    let lemma ← instruction addr
    let step := mkIdent `more
    rules := rules.push (← `(rwRule| $step ($lemma _)))
  evalTactic (← `(tactic| rw [$rules,*]))

elab "input_chain " lo:ident " to " hi:ident : tactic => do
  let first ← location lo
  let last ← location hi
  unless first ≤ last && (last-first) % 8 == 0 do throwError "expected CMP and branch pairs"
  for addr in [first : last : 8] do
    let a ← instruction addr
    let b ← instruction (addr+4)
    let next := Syntax.mkNumLit (toString (addr+8))
    let step := mkIdent `more
    evalTactic (← `(tactic| (
      refine Test.Checks.cons (next := $next) ?_ ?_
      · intro gas s
        rw [$step ($a _), $step ($b _)]
        rfl)))
  evalTactic (← `(tactic| exact .nil))

end GWBasic.Proofs.Interactive.Entry.Flow.Input
