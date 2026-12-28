import Lean.Elab.Command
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

end GWBasic.Tests.Architecture
