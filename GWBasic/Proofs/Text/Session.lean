import GWBasic.Proofs.Text.Observation

namespace GWBasic.Proofs.Text

open Core Validation

deriving instance DecidableEq for Spec.Session.Context
deriving instance DecidableEq for Kraken.MachineState
deriving instance DecidableEq for AArch64.State

/-- Only responses to readKey are fixed. Every checkBreak and every
pollKey continuation must pass, including the closed and idle cases. -/
def checkSession (keys : List Key) (limit : Nat) : Bool :=
  checkRun (scripted (Spec.Session.transition .terminal))
    (scripted (AArch64.Console.cycle .terminal AArch64.Console.statementSlice))
    [] limit (keys, {}) (keys, AArch64.Console.initial)

def SessionAgreement (keys : List Key) : Prop :=
  Agree (fun f => replay keys ((Spec.Session.runText {}).run f))
    (fun g => replay keys ((AArch64.Console.runKraken AArch64.Console.initial).run g))

theorem correct_iff_all_sessions : Correct ↔ ∀ keys, SessionAgreement keys :=
  loop_agree_iff_all_sessions (Spec.Session.transition .terminal)
    (AArch64.Console.cycle .terminal AArch64.Console.statementSlice) {} AArch64.Console.initial

theorem session_correct {keys : List Key} {limit : Nat}
    (pass : checkSession keys limit = true) : SessionAgreement keys := by
  apply agree_of_correspond
  intro f g
  unfold Spec.Session.runText AArch64.Console.runKraken
  rw [replay_loop, replay_loop]
  exact checkRun_sound _ _ pass f g

end GWBasic.Proofs.Text
