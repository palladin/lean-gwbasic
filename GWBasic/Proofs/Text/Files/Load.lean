import GWBasic.Proofs.Text.Files.Rows
import GWBasic.Proofs.Text.Files.Capture

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)
open Interactive.Entry (encoded)

section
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

end

section
variable {P : Invariant} {w : Spec.Workspace} {env : Spec.Environment} {m : MachineState}
  {line : List UInt8}

private theorem new_ok : LineOK (encoded "NEW") := by
  constructor
  · decide
  · change ∀ b ∈ ([78,69,87] : List UInt8), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> decide

def applyRow (m : MachineState) (line : List UInt8) :=
  AArch64.ProgramFile.edited (Console.submitFile Console.image none (Machine.submit m line))

theorem fresh (model : Model P) (fit : Fits w env m) :
    ∃ t, applyRow m (encoded "NEW") = .ok t ∧ Fits {} env.clear t := by
  obtain ⟨_,_,ready,saved⟩ := fit
  have h := model.submit ready saved new_ok
  rw [new_command] at h
  obtain ⟨editor,t,eq,valid⟩ := captured model.answers h []
  refine ⟨t,?_,valid⟩
  rw [applyRow,AArch64.ProgramFile.edited,eq]
  rfl

inductive Update (env : Spec.Environment) : Except Spec.Diagnostic Spec.Workspace →
    Except (Fault ⊕ List UInt8) MachineState → Prop where
  | ok {w m : _} (fit : Fits w env m) : Update env (.ok w) (.ok m)
  | error (d : Spec.Diagnostic) : Update env (.error d) (.error (.inr (message d)))

private theorem last_warning (n : Nat) :
    (warnings (n+1)).reverse = (encoded "Overflow\r\n").reverse ++ (warnings n).reverse := by
  rw [warnings, List.replicate_succ', List.flatten_append, List.reverse_append]
  rfl

theorem single (model : Model P) (fit : Fits w env m) (row : Row line) :
    Update env.clear (Spec.Files.edit w (Spec.parseInput line Spec.textKeywords)) (applyRow m line) := by
  obtain ⟨_,_,ready,saved⟩ := fit
  have h := model.submit ready saved row.toLineOK
  obtain ⟨n,eq⟩ := row_command w env row
  rw [eq] at h
  generalize Spec.Files.edit w (Spec.parseInput line Spec.textKeywords) = result at h ⊢
  cases result with
  | ok v =>
    dsimp only at h
    obtain ⟨editor,t,path,valid⟩ := captured model.answers h []
    rw [applyRow, AArch64.ProgramFile.edited, path, List.append_nil]
    cases n with
    | zero => exact .ok valid
    | succ i =>
      rw [last_warning]
      exact .ok valid
  | error d =>
    dsimp only at h
    obtain ⟨editor,t,path,_⟩ := captured model.answers h []
    rw [applyRow, AArch64.ProgramFile.edited, path, List.append_nil, List.reverse_append]
    have suffix : (warnings n).reverse = [] ∨ ∃ bs, (warnings n).reverse = 10 :: bs := by
      cases n with
      | zero => exact .inl rfl
      | succ i => rw [last_warning]; exact .inr ⟨_,rfl⟩
    rcases suffix with none | ⟨bs,some⟩
    · rw [none]; cases d <;> exact .error _
    · rw [some]; cases d <;> exact .error _

end

variable {P : Invariant} {w : Spec.Workspace} {env : Spec.Environment} {m : MachineState}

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
