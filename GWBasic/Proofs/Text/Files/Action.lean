import GWBasic.Proofs.Text.Files.Rows
import GWBasic.Proofs.Text.Files.Capture

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

open Interactive.Entry (encoded)
open Interactive.Entry.Flow (output_append)

def message (d : Spec.Diagnostic) := encoded (d.text ++ "\r\nOk\r\n")

private def response (w : Spec.Workspace) (env : Spec.Environment) :
    Except Spec.Diagnostic Spec.Workspace → Cycle Spec.Session.Context
  | .error d => output (message d) (.pure (.next (editing w env ⟨.editing, []⟩)))
  | .ok fresh => .pure (.next (editing fresh env.clear ⟨.editing, []⟩))

private theorem edit_command (w : Spec.Workspace) (env : Spec.Environment)
    (line : List UInt8) {x : Spec.Input} (h : Edit x) :
    ∃ n, Spec.Session.submitInput .terminal env (Spec.submit {work := w} line) x =
      output (warnings n) (response w env (Spec.Files.edit w x)) := by
  induction h with
  | invalid => exact ⟨0,rfl⟩
  | edit l =>
    refine ⟨0,?_⟩
    rw [Spec.Session.submitInput, Spec.Files.edit]
    simp only [Spec.submit]
    cases w.editWith Spec.textUsed l with
    | ok => rfl
    | error d => cases d <;> rfl
  | warning h ih =>
    obtain ⟨n,eq⟩ := ih
    refine ⟨n+1,?_⟩
    rw [Spec.Session.submitInput, eq, Spec.Files.edit, warnings_succ, output_append]
    rfl

theorem row_command (w : Spec.Workspace) (env : Spec.Environment)
    {line : List UInt8} (h : Row line) :
    ∃ n, command w env line = match Spec.Files.edit w (Spec.parseInput line Spec.textKeywords) with
      | .error d => output (warnings n ++ message d) (.pure (.next (editing w env ⟨.editing, []⟩)))
      | .ok fresh => output (warnings n) (.pure (.next (editing fresh env.clear ⟨.editing, []⟩))) := by
  obtain ⟨n,eq⟩ := edit_command w env line h.parse
  refine ⟨n,?_⟩
  rw [command,eq]
  cases Spec.Files.edit w (Spec.parseInput line Spec.textKeywords) with
  | error => dsimp only [response]; rw [output_append]
  | ok => rfl

theorem new_command (w : Spec.Workspace) (env : Spec.Environment) :
    command w env (encoded "NEW") = output (encoded "Ok\r\n")
      (.pure (.next (editing {} env.clear ⟨.editing, []⟩))) := by
  rfl

end GWBasic.Proofs.Text.Files
