import GWBasic.Core.ProgramFile
import GWBasic.Proofs.Simulation

/-! The prompt returns to related states on success and on every file
error. The device requests include the full path and bytes to save. -/

namespace GWBasic.Proofs.Text.Files

open Core Core.ProgramFile

variable {S T : Type} {R : S → T → Prop} {s : S} {t : T}

theorem prompt_matches (rep : R s t) (msg : String) :
    Matches R (prompt s msg) (prompt t msg) := by
  unfold prompt
  generalize (msg ++ "Ok\r\n").toUTF8.data.toList = bs
  induction bs with
  | nil => exact .next rep
  | cons _ _ ih => exact .request _ fun _ => ih

theorem run_matches {load : Batch.Rows → Cycle S} {load' : Batch.Rows → Cycle T}
    {listing : Unit → Except Fault String} {text : String}
    {basic : Unit → Cycle S} {basic' : Unit → Cycle T} (cmd : Command)
    (rep : R s t) (ordinary : Matches R (basic ()) (basic' ()))
    (read : ∀ source lines, rows source = .ok lines → Matches R (load lines) (load' lines))
    (write : listing () = .ok text) :
    Matches R (run s load (fun _ => .ok text) basic cmd) (run t load' listing basic' cmd) := by
  cases cmd with
  | ordinary => exact ordinary
  | missing | «syntax» | badName => exact prompt_matches rep _
  | load name =>
    apply Matches.request
    intro reply
    cases reply with
    | missing | invalid | failed => exact prompt_matches rep _
    | text src =>
      dsimp only
      cases h : rows src with
      | error _ => exact prompt_matches rep _
      | ok lines => exact read src lines h
  | save name =>
    simp only [run, write]
    split
    · exact prompt_matches rep _
    · apply Matches.request
      intro ok
      cases ok <;> exact prompt_matches rep _

end GWBasic.Proofs.Text.Files
