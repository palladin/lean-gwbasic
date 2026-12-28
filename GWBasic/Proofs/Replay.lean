import GWBasic.Spec.Session
import GWBasic.Proofs.Validation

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

private def scripted (step : S → Cycle S) (p : List Key × S) :=
  supply carry (.done (.ok ())) p.1 (step p.2)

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

private theorem replay_loop (step : S → Cycle S) (keys : List Key) (s : S) (f : Nat) :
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
