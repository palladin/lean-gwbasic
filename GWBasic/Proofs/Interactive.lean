import GWBasic.Proofs.Interactive.Interpreter
import GWBasic.Proofs.Interactive.Branch

/-! Consequences of interactive agreement for scripted sessions.
A script fixes the input and leaves every break reply open. -/

namespace GWBasic.Proofs

open GWBasic.Core Interactive Validation

theorem replay_correct (keys : List Key) :
    Agree (fun f => replay keys ((Spec.Session.run Spec.Session.boot).run f))
          (fun g => replay keys ((AArch64.runKraken AArch64.initial).run g)) :=
  interpreter_correct_iff_all_sessions.mp interpreter_correct keys

theorem no_counterexample
    (keys : List Key) (stops : List Bool) (n : Nat) :
    differs keys stops n = false := by
  apply Bool.eq_false_iff.mpr
  intro found
  exact counterexample found interpreter_correct

end GWBasic.Proofs
