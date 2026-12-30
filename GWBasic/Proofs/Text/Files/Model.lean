import GWBasic.Proofs.Text.Relation

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

/-- Only responses to a pending INPUT or LINE INPUT use the separate
resumption invariant. File operations never submit an answer. -/
def Answers (P : Invariant) : Prop :=
  ∀ {s c m}, P s c m → ∃ e work req, s.state = .answer e work req

/-- Enough of the ordinary command proof to drive an internal request. -/
structure Model (P : Invariant) : Prop where
  answers : Answers P
  submit : ∀ {w env packed s m line}, Ready packed s m → Saved w env packed s m → LineOK line →
    Matches (Related P) (command w env line)
      (Console.submitFile Console.image none (Machine.submit m line))

def Fits (w : Spec.Workspace) (env : Spec.Environment) (m : MachineState) :=
  ∃ packed s, Ready packed s m ∧ Saved w env packed s m

variable {P : Invariant} {w : Spec.Workspace} {env : Spec.Environment} {t : State}

theorem prompt_inv (answers : Answers P)
    (h : Related P (editing w env ⟨.editing, []⟩) t) :
    ∃ e m, t = .input e m ∧ Fits w env m := by
  generalize eq : editing w env ⟨.editing, []⟩ = ctx at h
  cases h with
  | prompt ready saved =>
    cases eq
    exact ⟨_,_,rfl,_,_,ready,saved⟩
  | listing waiting | program waiting | paused waiting => cases waiting <;> cases eq
  | running active =>
    obtain ⟨e,s,r,ha⟩ := answers active
    rw [← eq] at ha
    contradiction
  | @editing wait _ _ _ m _ _ _ submit =>
    cases wait with
    | answer => cases eq
    | prompt =>
      obtain ⟨_,_,_,ha⟩ := answers (submit [] _ LineOK.empty (submit_transfers m LineOK.empty))
      contradiction

theorem listing_inv (answers : Answers P) {rt : Runtime} {ls}
    (h : Related P (Control.Listing.waiting w rt none ls) t) :
    ∃ m, t = .running none m ∧ Control.Listing.Suspended (Control.Listing.waiting w rt none ls) m := by
  generalize eq : Control.Listing.waiting w rt none ls = ctx at h
  cases h with
  | listing waiting => exact ⟨_,rfl,waiting⟩
  | program waiting | paused waiting =>
    have pending := congrArg (fun x : Spec.Session.Context => match x.state with
      | .running s => s.pending
      | _ => .input []) eq
    cases waiting <;> contradiction
  | running active =>
    obtain ⟨e,s,r,ha⟩ := answers active
    rw [← eq] at ha
    contradiction
  | prompt => cases eq
  | @editing wait => cases wait <;> cases eq

end GWBasic.Proofs.Text.Files
