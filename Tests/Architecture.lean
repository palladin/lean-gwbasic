import Lean.Elab.Command
import Lean.Util.CollectAxioms
import GWBasic

/-! Inspect Lean's resolved imports, including private imports in quotation modules.
Checking every edge also catches indirect dependencies through Core. -/

namespace GWBasic.Tests.Architecture

open Lean

private def allowed (src dep : Name) : Bool :=
  if [`Init, `Std, `Lean, `GWBasic.Core].any (·.isPrefixOf dep) then true
  else if (`GWBasic.Core).isPrefixOf src then false
  else if (`GWBasic.Spec).isPrefixOf src then (`GWBasic.Spec).isPrefixOf dep
  else if (`GWBasic.AArch64).isPrefixOf src then
    (`GWBasic.AArch64).isPrefixOf dep || (`Kraken).isPrefixOf dep
  else
    [`GWBasic.Spec, `GWBasic.AArch64, `GWBasic.Proofs, `Kraken].any (·.isPrefixOf dep)

run_cmd
  let env ← getEnv
  for root in [`GWBasic.Core, `GWBasic.Spec, `GWBasic.AArch64, `GWBasic.Proofs] do
    unless (env.getModuleIdx? root).isSome do
      throwError "The GWBasic entry point is missing {root}"
  let header := env.header
  for src in header.moduleNames, data in header.moduleData do
    if (`GWBasic).isPrefixOf src then
      for dep in data.imports do
        unless allowed src dep.module do
          throwError "Unexpected dependency from {src} to {dep.module}"

-- A placeholder or an unchecked computation anywhere in the proof
-- would add a dependency beyond Lean's standard axioms.
run_cmd
  for decl in [``GWBasic.Proofs.interpreter_correct,
      ``GWBasic.Proofs.Interactive.Entry.Flow.Loop.forCorrect,
      ``GWBasic.Proofs.Interactive.Entry.Flow.Loop.nextCorrect,
      ``GWBasic.Proofs.Interactive.Entry.Flow.Input.pass,
      ``GWBasic.Proofs.interpreter_correct_iff_no_counterexample,
      ``GWBasic.Proofs.Interactive.Entry.Flow.Expression.operators,
      ``GWBasic.Proofs.Interactive.Entry.Flow.Conditional.correct,
      ``GWBasic.Proofs.session_correct,
      ``GWBasic.Proofs.file_correct, ``GWBasic.AArch64.checkedProgram_ok] do
    for dep in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{decl} depends on the unexpected axiom {dep}"

-- Proof sites follow the linked labels, with byte offsets for local steps.
open GWBasic.Proofs.Interactive.Entry

#guard pc%L.sumInt_4 == pc%L.sumInt + 4
#guard !(Site.resolve `L.missingLabel).isOk
#guard !(Site.resolve `L.sumInt_2).isOk
#guard !(Site.resolve `L.sumInt_1000000).isOk

end GWBasic.Tests.Architecture
