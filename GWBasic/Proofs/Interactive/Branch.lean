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
  | pollKey
  | readKey
  | checkBreak
  | writeByte (byte : UInt8)
  | clearScreen
  | notice (tag : Notice)
  | loadText (path : String)
  | saveText (path source : String)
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
def follow (keys : List Key) (stops : List Bool) (polls : List Poll)
    (reads : List FileRead) (writes : List Bool) : Prefix → List Event
  | .pure a => [finish a]
  | .impure .pollKey k => .pollKey :: follow keys stops polls.tail reads writes (k (polls.headD .idle))
  | .impure .readKey k => .readKey :: follow keys.tail stops polls reads writes (k (keys.headD .eof))
  | .impure .checkBreak k => .checkBreak :: follow keys stops.tail polls reads writes (k (stops.headD false))
  | .impure .step k => .step :: follow keys stops polls reads writes (k ())
  | .impure (.writeByte b) k => .writeByte b :: follow keys stops polls reads writes (k ())
  | .impure .clearScreen k => .clearScreen :: follow keys stops polls reads writes (k ())
  | .impure (.notice tag) k => .notice tag :: follow keys stops polls reads writes (k ())
  | .impure (.loadText path) k =>
    .loadText path :: follow keys stops polls reads.tail writes (k (reads.headD .missing))
  | .impure (.saveText path source) k =>
    .saveText path source :: follow keys stops polls reads writes.tail (k (writes.headD false))

private theorem follow_ne_nil (keys stops polls reads writes) (x : Prefix) : follow keys stops polls reads writes x ≠ [] := by
  cases x with
  | pure => simp [follow]
  | impure op => cases op <;> simp [follow]

/-- Pointwise branch equality recovers extensional equality of every
continuation, including the continuations of readKey and checkBreak. -/
theorem follow_ext {x y : Prefix}
    (h : ∀ keys stops polls reads writes, follow keys stops polls reads writes x = follow keys stops polls reads writes y) : x = y := by
  induction x generalizing y with
  | pure a =>
    have root := h [] [] [] [] []
    cases y with
    | pure b => exact congrArg Freer.pure (finish_injective (List.cons.inj root).1)
    | impure op k =>
      cases op <;> simp only [follow, List.cons.injEq] at root <;>
        exact absurd root.2.symm (follow_ne_nil _ _ _ _ _ _)
  | impure op k ih =>
    have root := h [] [] [] [] []
    cases y with
    | pure =>
      cases op <;> simp only [follow, List.cons.injEq] at root <;>
        exact absurd root.2 (follow_ne_nil _ _ _ _ _ _)
    | impure other l =>
      cases op <;> cases other <;> simp only [follow, List.cons.injEq] at root <;>
        try cases root.1
      all_goals
        apply congrArg (Freer.impure _)
        funext a
        apply ih
        intro keys stops polls reads writes
        first
        | exact (List.cons.inj (h (a :: keys) stops polls reads writes)).2
        | exact (List.cons.inj (h keys (a :: stops) polls reads writes)).2
        | exact (List.cons.inj (h keys stops (a :: polls) reads writes)).2
        | exact (List.cons.inj (h keys stops polls (a :: reads) writes)).2
        | exact (List.cons.inj (h keys stops polls reads (a :: writes))).2
        | exact (List.cons.inj (h keys stops polls reads writes)).2

open Validation

/-- On the selected sequence of keys, replay and unrestricted execution
have the same observations for every possible sequence of break replies. -/
theorem follow_replay (n : Nat) (keys stops polls reads writes) (x : Tree) :
    follow keys stops polls reads writes (takeEvents n (replay keys x)) =
    follow keys stops polls reads writes (takeEvents n x) := by
  induction n generalizing keys stops polls reads writes x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | pure a => cases a <;> rfl
    | impure op k =>
      cases op with
      | readKey =>
        change Event.readKey :: follow keys.tail stops polls reads writes
          (takeEvents n (if keys.headD .eof = keys.headD .eof then
            replay keys.tail (k (keys.headD .eof)) else .pure (.done (.ok ())))) =
          Event.readKey :: follow keys.tail stops polls reads writes (takeEvents n (k (keys.headD .eof)))
        rw [ite_eq_left rfl, ih]
      | _ => exact congrArg (List.cons _) (ih _ _ _ _ _ _)

/-- Check for a finite distinguishing observation. The CPU model here is
only an evaluation optimization. The theorem below refers to runKraken. -/
def differs (keys : List Key) (stops : List Bool) (n : Nat) (polls : List Poll := [])
    (reads : List FileRead := []) (writes : List Bool := []) : Bool :=
  let observe (p : Execution) := follow keys stops polls reads writes (takeEvents n (p.run n))
  decide (observe (Spec.Session.run Spec.Session.boot) ≠
    observe (AArch64.Model.session AArch64.Model.boot))

end GWBasic.Proofs.Interactive

namespace GWBasic.Proofs

open GWBasic.Core Interactive Validation

/-- Replays separate the full interaction trees. The quantifier runs over
every finite sequence of keys, with no bound on its length. -/
theorem loop_agree_iff_all_sessions {S T : Type}
    (left : S → Cycle S) (right : T → Cycle T) (s : S) (t : T) :
    Agree (loop left s).run (loop right t).run ↔
    ∀ keys : List Key,
      Agree (fun f => replay keys ((loop left s).run f))
            (fun g => replay keys ((loop right t).run g)) := by
  rw [loop_agree_iff]
  simp only [replay_agree_iff]
  constructor
  · intro same keys n
    exact replay_congr keys (same n)
  · intro same n
    apply follow_ext
    intro keys stops polls reads writes
    rw [← follow_replay, ← follow_replay n keys stops polls reads writes ((loop right t).run n),
      same keys n]

theorem interpreter_correct_iff_all_sessions :
    Agree (Spec.Session.run Spec.Session.boot).run
          (AArch64.runKraken AArch64.initial).run ↔
    ∀ keys : List Key,
      Agree (fun f => replay keys ((Spec.Session.run Spec.Session.boot).run f))
            (fun g => replay keys ((AArch64.runKraken AArch64.initial).run g)) :=
  loop_agree_iff_all_sessions Spec.Session.cycle AArch64.cycle Spec.Session.boot AArch64.initial

/-- A failure of unrestricted agreement always has a finite witness,
even when the session itself, or a program it runs, is infinite. -/
theorem interpreter_correct_iff_no_counterexample :
    Agree (Spec.Session.run Spec.Session.boot).run
          (AArch64.runKraken AArch64.initial).run ↔
      ¬ ∃ (keys : List Key) (stops : List Bool) (n : Nat) (polls : List Poll)
          (reads : List FileRead) (writes : List Bool), differs keys stops n polls reads writes = true := by
  rw [funext AArch64.runKraken_eq_model, Spec.Session.run, AArch64.Model.session, loop_agree_iff]
  constructor
  · rintro same ⟨keys, stops, n, polls, reads, writes, diff⟩
    exact of_decide_eq_true diff (congrArg (follow keys stops polls reads writes) (same n))
  · intro noCounterexample n
    apply follow_ext
    intro keys stops polls reads writes
    apply Classical.byContradiction
    intro ne
    exact noCounterexample ⟨keys, stops, n, polls, reads, writes, decide_eq_true ne⟩

theorem counterexample {keys stops n polls reads writes}
    (found : differs keys stops n polls reads writes = true) :
    ¬ Agree (Spec.Session.run Spec.Session.boot).run
            (AArch64.runKraken AArch64.initial).run :=
  fun h => interpreter_correct_iff_no_counterexample.mp h ⟨keys, stops, n, polls, reads, writes, found⟩

end GWBasic.Proofs
