import GWBasic.Proofs.Text.Files.Receive

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

open Interactive.Entry (encoded)

variable {P : Invariant} {w : Spec.Workspace} {env : Spec.Environment}
  {m : MachineState}

private theorem applyRows (model : Model P) (fit : Fits w env.clear m)
    {lines : Batch.Rows} (ok : ∀ line ∈ lines, Row line) :
    Update env.clear
      (lines.foldlM (fun v line => Spec.Files.edit v (Spec.parseInput line Spec.textKeywords)) w)
      (lines.foldlM applyRow m) := by
  induction lines generalizing w m with
  | nil => exact .ok fit
  | cons line lines ih =>
    have step := single model fit (ok line (by simp))
    rw [List.foldlM_cons,List.foldlM_cons]
    generalize Spec.Files.edit w (Spec.parseInput line Spec.textKeywords) = x at step ⊢
    generalize applyRow m line = y at step ⊢
    cases step with
    | error d => exact .error d
    | ok fit' => exact ih fit' (fun b mem => ok b (List.mem_cons_of_mem _ mem))

def loaded (w : Spec.Workspace) (env : Spec.Environment) (lines : Batch.Rows) :
    Cycle Spec.Session.Context :=
  match Spec.Files.load lines with
  | .error d => Core.ProgramFile.error (editing w env ⟨.editing, []⟩) d.text
  | .ok fresh => Core.ProgramFile.prompt (editing fresh env.clear ⟨.editing, []⟩)

/-- Commit only after the last edit. On the first error the original
program, variables and prompt representation are still available. -/
theorem read (model : Model P) {packed s}
    (ready : Ready packed s m) (saved : Saved w env packed s m)
    (src lines) (valid : Core.ProgramFile.rows src = .ok lines) :
    Returned (loaded w env lines) (AArch64.ProgramFile.load (Console.submitFile Console.image) m lines) := by
  obtain ⟨t,cleared,fit⟩ := fresh model (m := m) (env := env) (w := w) ⟨_,_,ready,saved⟩
  have result := applyRows model fit (rows valid)
  change Update env.clear (Spec.Files.load lines) _ at result
  unfold applyRow at cleared result
  unfold encoded at cleared
  rw [loaded,AArch64.ProgramFile.load,cleared]
  simp only [bind, Except.bind]
  generalize Spec.Files.load lines = x at result ⊢
  generalize lines.foldlM (fun v line => AArch64.ProgramFile.edited
    (Console.submitFile Console.image none (Machine.submit v line))) t = y at result ⊢
  cases result with
  | ok fit =>
    obtain ⟨_,_,prompt,stored⟩ := fit
    exact .prompt (encoded "Ok\r\n") prompt stored
  | error d =>
    cases d <;> exact .prompt _ ready saved

end GWBasic.Proofs.Text.Files
