import GWBasic.Proofs

namespace GWBasic.Tests

open GWBasic.Core
open GWBasic.AArch64 (initial runKraken)

example (rows : Batch.Rows) :
    Agree (Batch.run AArch64.Model.batch rows).run (Batch.run AArch64.batch rows).run :=
  AArch64.File.model_file_correct rows

example : Agree (AArch64.Model.session AArch64.Model.boot).run (runKraken initial).run :=
  AArch64.model_boot_correct

open GWBasic.Proofs GWBasic.Proofs.Interactive

-- These are the interactive runners used by the text-mode CLI.
example :
    Agree (Spec.Session.runText {}).run
      (AArch64.Console.runKraken AArch64.Console.initial).run :=
  Proofs.Text.interpreter_correct

example (f : Nat) :
    (Spec.Session.runText {}).run f =
      (AArch64.Console.runKraken AArch64.Console.initial).run f :=
  (Proofs.Text.interpreter_correspond f f).same rfl

example (n f g : Nat) (fuel : f ≥ n ∧ g ≥ n) :
    Complete (takeEvents n ((Spec.Session.runText {}).run f)) ∧
    takeEvents n ((Spec.Session.runText {}).run f) =
      takeEvents n ((AArch64.Console.runKraken AArch64.Console.initial).run g) :=
  (Proofs.Text.interpreter_correspond f g).prefixes n fuel.1 fuel.2

-- The dispatcher checks the handlers against the linked instructions.
open GWBasic.Proofs.Interactive.Entry.Flow
example : Expression.Operators := Expression.operators
example : Handle (.keyword .branch) := Conditional.correct (correction Listing.renderLine)
example : Input.Pass := Input.pass (correction Listing.renderLine)
example : Handle (.keyword .forLoop) := Loop.forCorrect Expression.operators
example : Handle (.keyword .nextLoop) := Loop.nextCorrect

example :
    Agree (Spec.Session.run Spec.Session.boot).run (runKraken initial).run :=
  interpreter_correct

-- Equal fuel gives the same tree, including any remaining fuel at a leaf.
example (f : Nat) :
    (Spec.Session.run Spec.Session.boot).run f = (runKraken initial).run f :=
  (interpreter_correspond f f).same rfl

-- At depth n, n already suffices on each side, even for an infinite session.
example (n f g : Nat) (fuel : f ≥ n ∧ g ≥ n) :
    Complete (takeEvents n ((Spec.Session.run Spec.Session.boot).run f)) ∧
    takeEvents n ((Spec.Session.run Spec.Session.boot).run f) =
      takeEvents n ((runKraken initial).run g) :=
  (interpreter_correspond f g).prefixes n fuel.1 fuel.2

example (keys : List Key) :
    Agree (fun f => Validation.replay keys ((Spec.Session.run Spec.Session.boot).run f))
          (fun g => Validation.replay keys ((runKraken initial).run g)) :=
  replay_correct keys

example (keys : List Key) (stops : List Bool) (n : Nat) : differs keys stops n = false :=
  no_counterexample keys stops n

example :
    Agree (Spec.Session.run Spec.Session.boot).run (runKraken initial).run ↔
      ¬ ∃ keys stops n polls reads writes, differs keys stops n polls reads writes = true :=
  interpreter_correct_iff_no_counterexample

example (s : AArch64.CPU.State) (w : Spec.Workspace) (h : Stored w s) (n : Nat)
    (bound : n ≤ capacity) :
    ∃ t, Stored w t ∧ AArch64.Model.execute none (AArch64.CPU.submit s (List.replicate n 32)) =
      .pure (.next (.input ⟨.editing, []⟩ t)) := by
  have ok : LineOK (List.replicate n 32) := by
    refine ⟨by simpa using bound, ?_⟩
    intro b mem
    obtain rfl := (List.mem_replicate.mp mem).2
    decide
  exact (Entry.blank h ok).2

end GWBasic.Tests
