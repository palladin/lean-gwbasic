import GWBasic.Spec.Session
import GWBasic.Proofs.Validation
import GWBasic.Proofs.Stability

/-! Fix the keys of a session, leaving all break choices open. The
same handler works on a single transition or on the complete effect tree. -/

namespace GWBasic.Proofs.Validation

open GWBasic.Core GWBasic.Spec.Session

variable {S α β : Type}

private def supply (finish : List Key → α → β) (stop : β) (keys : List Key) :
    Freer Effect α → Freer Effect β
  | .pure a => .pure (finish keys a)
  | .impure .readKey k =>
    .impure .readKey fun a =>
      if a = keys.headD .eof then supply finish stop keys.tail (k a) else .pure stop
  | .impure .checkBreak k => .impure .checkBreak fun b => supply finish stop keys (k b)
  | .impure (.writeByte b) k => .impure (.writeByte b) fun r => supply finish stop keys (k r)
  | .impure (.notice tag) k => .impure (.notice tag) fun r => supply finish stop keys (k r)
  | .impure .clearScreen k => .impure .clearScreen fun r => supply finish stop keys (k r)
  | .impure .step k => .impure .step fun r => supply finish stop keys (k r)

/-- Retain each readKey request. Only the scripted reply continues the
session. Other replies close the branch immediately. EOF follows the script. -/
def replay (keys : List Key) (x : Tree) : Tree := supply (fun _ a => a) (.done (.ok ())) keys x

private def carry (keys : List Key) : Control S → Control (List Key × S)
  | .next s => .next (keys, s)
  | .done r => .done r

/-- An individual cycle under the same key handler as replay. -/
def replayCycle (keys : List Key) (x : Cycle S) : Cycle (List Key × S) :=
  supply carry (.done (.ok ())) keys x

def scripted (step : S → Cycle S) (p : List Key × S) :=
  replayCycle p.1 (step p.2)

private theorem replay_resume {f : Nat} {left : S → Execution}
    {right : List Key × S → Execution}
    (ih : ∀ keys s, replay keys ((left s).run f) = (right (keys, s)).run f)
    (keys : List Key) (x : Cycle S) :
    replay keys ((resume left x).run f) = (resume right (supply carry (.done (.ok ())) keys x)).run f := by
  induction x generalizing keys with
  | pure a =>
    cases a with
    | next => exact ih _ _
    | done => rfl
  | impure op k rest =>
    cases op with
    | readKey =>
      refine congrArg (Freer.impure Effect.readKey) (funext fun a => ?_)
      change (if a = keys.headD .eof then replay keys.tail ((resume left (k a)).run f)
             else .pure (.done (.ok ()))) =
        (resume right (if a = keys.headD .eof then supply carry (.done (.ok ())) keys.tail (k a)
             else .pure (.done (.ok ())))).run f
      split
      · exact rest _ _
      · rfl
    | _ => exact congrArg (Freer.impure _) (funext fun a => rest a keys)

theorem replay_loop (step : S → Cycle S) (keys : List Key) (s : S) (f : Nat) :
    replay keys ((loop step s).run f) = (loop (scripted step) (keys, s)).run f := by
  induction f generalizing keys s with
  | zero => rfl
  | succ f ih =>
    obtain ⟨a, unroll, recur⟩ := Program.run_fix_succ
      (fun self s => resume self (tick step s)) f
    obtain ⟨b, unroll', recur'⟩ := Program.run_fix_succ
      (fun self s => resume self (tick (scripted step) s)) f
    unfold loop
    rw [unroll, unroll']
    exact replay_resume (left := a) (right := b) (f := f)
      (fun keys s => by rw [recur, recur']; exact ih keys s) keys (tick step s)

theorem replay_agree_iff {T : Type} (left : S → Cycle S) (right : T → Cycle T)
    (s : S) (t : T) (keys : List Key) :
    Agree (fun f => replay keys ((loop left s).run f))
          (fun g => replay keys ((loop right t).run g)) ↔
      ∀ n, takeEvents n (replay keys ((loop left s).run n)) =
           takeEvents n (replay keys ((loop right t).run n)) := by
  simp only [replay_loop]
  exact loop_agree_iff _ _ _ _

/-- Decide which branch a replay retains, using only an observed prefix.
When the last request is the cut boundary, even a discarded reply is cut. -/
private def restrictKeys : Nat → List Key → Freer Effect (Leaf Result) →
    Freer Effect (Leaf Result)
  | 0, _, _ => .pure .cut
  | _ + 1, _, .pure result => .pure result
  | n + 1, keys, .impure .readKey k => .impure .readKey fun a =>
      if a = keys.headD .eof then restrictKeys n keys.tail (k a)
      else takeEvents n (.pure (.done (.ok ())))
  | n + 1, keys, .impure op k => .impure op fun a => restrictKeys n keys (k a)

private theorem replay_prefix (n : Nat) (keys) (x : Tree) :
    takeEvents n (replay keys x) = restrictKeys n keys (takeEvents n x) := by
  induction n generalizing keys x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | pure a => cases a <;> rfl
    | impure op k =>
      cases op with
      | readKey =>
        simp only [replay, supply, takeEvents, restrictKeys]
        apply congrArg (Freer.impure Effect.readKey)
        funext a
        split
        · exact ih _ _
        · rfl
      | _ => exact congrArg (Freer.impure _) (funext fun _ => ih _ _)

theorem replay_congr (keys : List Key) {x y : Tree} {n}
    (h : takeEvents n x = takeEvents n y) :
    takeEvents n (replay keys x) = takeEvents n (replay keys y) := by
  rw [replay_prefix, replay_prefix, h]

deriving instance DecidableEq for State
deriving instance DecidableEq for AArch64.Model.State

def checkSession (keys : List Key) (limit : Nat) :=
  checkRun (scripted cycle) (scripted AArch64.Model.cycle) [] limit (keys, boot) (keys, AArch64.Model.boot)

theorem session_correspond {keys : List Key} {limit : Nat} (pass : checkSession keys limit = true)
    (f g : Nat) :
    Correspond f g (replay keys ((Spec.Session.run boot).run f))
      (replay keys ((AArch64.Model.session AArch64.Model.boot).run g)) := by
  unfold Spec.Session.run AArch64.Model.session
  rw [replay_loop, replay_loop]
  exact checkRun_sound _ _ pass f g

end GWBasic.Proofs.Validation
