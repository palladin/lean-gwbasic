import GWBasic.Proofs.Text.Files.Device
import GWBasic.Proofs.Text.Files.Parser
import GWBasic.Proofs.Text.Files.Load
import GWBasic.Proofs.Text.Files.Listing

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

/-- The device interpreter and the BASIC CPU agree at the prompt for
ordinary commands and for all file request and reply combinations. -/
theorem matches_prompt {P : Invariant} {w env packed s m line} (h : Model P)
    (ready : Ready packed s m) (saved : Saved w env packed s m) (ok : LineOK line) :
    Matches (Related P) (Spec.Session.transition .terminal (editing w env ⟨.ready, line⟩))
      (Console.enter Console.image Console.statementSlice m line) := by
  have flag := ready.rep.state.data.mem 876 (by decide)
  have idle := ready.stored.idle 0 (by decide)
  change s.mem[(876 : Word)]?.getD 0 = 0 at idle
  rw [idle] at flag
  rw [Console.enter, ite_eq_left flag, AArch64.ProgramFile.run, Parser.correct line ok]
  exact run_matches (load := loaded w env)
    (load' := AArch64.ProgramFile.load (Console.submitFile Console.image) m)
    (listing := fun _ => AArch64.ProgramFile.listing (Console.submitFile Console.image) m)
    (text := Spec.Files.listing w)
    (basic := fun _ => command w env line)
    (basic' := fun _ => Console.submitFile Console.image none (Machine.submit m line))
    (Spec.Files.parse line) (.prompt ready saved LineOK.empty Reader.empty_editor)
    (h.submit ready saved ok) (fun src lines rows => (read h ready saved src lines rows).matches)
    (listing h ready saved)

end GWBasic.Proofs.Text.Files
