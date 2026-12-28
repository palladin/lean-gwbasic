import GWBasic.Proofs.Stability
import GWBasic.Proofs.Correctness

/-! A finite branch of the interactive observation tree. Keys and break
replies are independent. Neither one is fixed in the agreement theorem. -/

namespace GWBasic.Proofs.Interactive

open GWBasic.Core

inductive Event where
  | cut
  | timeout
  | close
  | fault (reason : Fault)
  | step
  | readKey
  | checkBreak
  | writeByte (byte : UInt8)
  | clearScreen
  | notice (tag : Notice)
  deriving DecidableEq, Repr

private def finish : Leaf Result → Event
  | .cut => .cut
  | .timeout => .timeout
  | .done (.ok _) => .close
  | .done (.error e) => .fault e

private theorem finish_injective {x y : Leaf Result} (h : finish x = finish y) : x = y := by
  cases x <;> cases y <;> try rfl
  case done.done a b => cases a <;> cases b <;> simp_all [finish]
  all_goals first | contradiction | cases ‹Result› <;> contradiction

abbrev Prefix := Freer Effect (Leaf Result)

/-- After the supplied replies, the defaults are EOF and no break. Every
finite branch can be selected by supplying enough replies of each kind. -/
def follow (keys : List Key) (stops : List Bool) : Prefix → List Event
  | .pure a => [finish a]
  | .impure .readKey k => .readKey :: follow keys.tail stops (k (keys.headD .eof))
  | .impure .checkBreak k => .checkBreak :: follow keys stops.tail (k (stops.headD false))
  | .impure .step k => .step :: follow keys stops (k ())
  | .impure (.writeByte b) k => .writeByte b :: follow keys stops (k ())
  | .impure .clearScreen k => .clearScreen :: follow keys stops (k ())
  | .impure (.notice tag) k => .notice tag :: follow keys stops (k ())

private theorem follow_ne_nil (keys stops) (x : Prefix) : follow keys stops x ≠ [] := by
  cases x with
  | pure => simp [follow]
  | impure op => cases op <;> simp [follow]

/-- Pointwise branch equality recovers extensional equality of every
continuation, including the continuations of readKey and checkBreak. -/
theorem follow_ext {x y : Prefix}
    (h : ∀ keys stops, follow keys stops x = follow keys stops y) : x = y := by
  induction x generalizing y with
  | pure a =>
    have root := h [] []
    cases y with
    | pure b => exact congrArg Freer.pure (finish_injective (List.cons.inj root).1)
    | impure op k =>
      cases op <;> simp only [follow, List.cons.injEq] at root <;>
        exact absurd root.2.symm (follow_ne_nil _ _ _)
  | impure op k ih =>
    have root := h [] []
    cases y with
    | pure =>
      cases op <;> simp only [follow, List.cons.injEq] at root <;>
        exact absurd root.2 (follow_ne_nil _ _ _)
    | impure other l =>
      cases op <;> cases other <;> simp only [follow, List.cons.injEq] at root <;>
        try cases root.1
      all_goals
        apply congrArg (Freer.impure _)
        funext a
        apply ih
        intro keys stops
        first
        | exact (List.cons.inj (h (a :: keys) stops)).2
        | exact (List.cons.inj (h keys (a :: stops))).2
        | exact (List.cons.inj (h keys stops)).2

open Validation

/-- On the selected sequence of keys, replay and unrestricted execution
have the same observations for every possible sequence of break replies. -/
theorem follow_replay (n : Nat) (keys stops) (x : Tree) :
    follow keys stops (takeEvents n (replay keys x)) =
    follow keys stops (takeEvents n x) := by
  induction n generalizing keys stops x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | pure a => cases a <;> rfl
    | impure op k =>
      cases op with
      | readKey =>
        change Event.readKey :: follow keys.tail stops
          (takeEvents n (if keys.headD .eof = keys.headD .eof then
            replay keys.tail (k (keys.headD .eof)) else .pure (.done (.ok ())))) =
          Event.readKey :: follow keys.tail stops (takeEvents n (k (keys.headD .eof)))
        rw [ite_eq_left rfl, ih]
      | _ => exact congrArg (List.cons _) (ih _ _ _)

/-- Check for a finite distinguishing observation. The CPU model here is
only an evaluation optimization. The theorem below refers to runKraken. -/
def differs (keys : List Key) (stops : List Bool) (n : Nat) : Bool :=
  let observe (p : Execution) := follow keys stops (takeEvents n (p.run n))
  decide (observe (Spec.Session.run Spec.Session.boot) ≠
    observe (AArch64.Model.session AArch64.Model.boot))

end GWBasic.Proofs.Interactive

namespace GWBasic.Proofs

open GWBasic.Core Interactive Validation

/-- Replays separate the full interaction trees. The quantifier runs over
every finite sequence of keys, with no bound on its length. -/
theorem interpreter_correct_iff_all_sessions :
    Agree (Spec.Session.run Spec.Session.boot).run
          (AArch64.runKraken AArch64.initial).run ↔
    ∀ keys : List Key,
      Agree (fun f => replay keys ((Spec.Session.run Spec.Session.boot).run f))
            (fun g => replay keys ((AArch64.runKraken AArch64.initial).run g)) := by
  unfold Spec.Session.run AArch64.runKraken
  rw [loop_agree_iff]
  simp only [replay_agree_iff]
  constructor
  · intro same keys n
    exact replay_congr keys (same n)
  · intro same n
    apply follow_ext
    intro keys stops
    rw [← follow_replay, ← follow_replay n keys stops ((loop AArch64.cycle AArch64.initial).run n),
      same keys n]

/-- A failure of unrestricted agreement always has a finite witness,
even when the session itself, or a program it runs, is infinite. -/
theorem interpreter_correct_iff_no_counterexample :
    Agree (Spec.Session.run Spec.Session.boot).run
          (AArch64.runKraken AArch64.initial).run ↔
      ¬ ∃ (keys : List Key) (stops : List Bool) (n : Nat), differs keys stops n = true := by
  rw [funext AArch64.runKraken_eq_model, Spec.Session.run, AArch64.Model.session, loop_agree_iff]
  constructor
  · rintro same ⟨keys, stops, n, diff⟩
    exact of_decide_eq_true diff (congrArg (follow keys stops) (same n))
  · intro noCounterexample n
    apply follow_ext
    intro keys stops
    apply Classical.byContradiction
    intro ne
    exact noCounterexample ⟨keys, stops, n, decide_eq_true ne⟩

theorem counterexample {keys stops n} (found : differs keys stops n = true) :
    ¬ Agree (Spec.Session.run Spec.Session.boot).run
            (AArch64.runKraken AArch64.initial).run :=
  fun h => interpreter_correct_iff_no_counterexample.mp h ⟨keys, stops, n, found⟩

end GWBasic.Proofs
