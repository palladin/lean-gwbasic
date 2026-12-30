import GWBasic.Proofs.Interactive.Branch
import GWBasic.Spec.Commands
import GWBasic.AArch64.Console

namespace GWBasic.Proofs.Text

open Core Interactive

/-- Both sides of the actual interactive text-mode comparison. -/
def Correct : Prop :=
  Agree (Spec.Session.runText {}).run (AArch64.Console.runKraken AArch64.Console.initial).run

theorem spec_productive (s : Spec.Session.Context) : Productive (Spec.Session.runText s).run :=
  fun n => ⟨n, fun f h => loop_complete (Spec.Session.transition .terminal) s f n h⟩

theorem kraken_productive (s : AArch64.State) : Productive (AArch64.Console.runKraken s).run :=
  fun n => ⟨n, fun f h => loop_complete (AArch64.Console.cycle .terminal AArch64.Console.statementSlice) s f n h⟩

def observe (p : Execution) (keys : List Key) (stops : List Bool) (polls : List Poll)
    (n : Nat) (reads : List FileRead := []) (writes : List Bool := []) : List Event :=
  follow keys stops polls reads writes (takeEvents n (p.run n))

/-- The CPU here is the one used by the terminal, including the text
workspace and the INKEY$ marker. Keyboard, break, poll and file replies vary independently. -/
def differs (keys : List Key) (stops : List Bool) (polls : List Poll) (n : Nat)
    (reads : List FileRead := []) (writes : List Bool := []) : Bool :=
  decide (observe (Spec.Session.runText {}) keys stops polls n reads writes ≠
    observe (AArch64.Console.runKraken AArch64.Console.initial) keys stops polls n reads writes)

theorem correct_iff_no_counterexample :
    Correct ↔ ¬ ∃ keys stops polls n reads writes, differs keys stops polls n reads writes = true := by
  unfold Correct Spec.Session.runText AArch64.Console.runKraken
  rw [loop_agree_iff]
  constructor
  · rintro same ⟨keys, stops, polls, n, reads, writes, diff⟩
    exact of_decide_eq_true diff (congrArg (follow keys stops polls reads writes) (same n))
  · intro noCounterexample n
    apply follow_ext
    intro keys stops polls reads writes
    apply Classical.byContradiction
    intro ne
    exact noCounterexample ⟨keys, stops, polls, n, reads, writes, decide_eq_true ne⟩

theorem counterexample {keys stops polls n reads writes} (found : differs keys stops polls n reads writes = true) :
    ¬ Correct :=
  fun h => correct_iff_no_counterexample.mp h ⟨keys, stops, polls, n, reads, writes, found⟩

end GWBasic.Proofs.Text
