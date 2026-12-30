import GWBasic.Proofs.Text.Files.Action

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

open Interactive.Entry (encoded)

variable {P : Invariant} {w : Spec.Workspace} {env : Spec.Environment}
  {m : MachineState} {line : List UInt8}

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

end GWBasic.Proofs.Text.Files
