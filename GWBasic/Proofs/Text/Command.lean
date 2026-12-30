import GWBasic.Spec.Commands
import GWBasic.Proofs.Text.Diagnostic
import GWBasic.Proofs.Interactive.Language

namespace GWBasic.Proofs.Text

open Core AArch64 Interactive
open Kraken.AArch64 (MachineState)

abbrev Scanner (packed : Spec.Workspace) (line : List UInt8) :=
  Interactive.Entry.Scanner packed line Spec.textKeywords Interactive.Entry.Extended.Reader.available

/-- The high-level state keeps text keywords spelled out, while the
packed workspace contains one byte per reserved word. -/
def command (w : Spec.Workspace) (env : Spec.Environment) (line : List UInt8) :=
  Spec.Session.submitInput .terminal env (Spec.submit {work := w} line) (Spec.parseInput line Spec.textKeywords)

def editing (w : Spec.Workspace) (env : Spec.Environment) (e : Spec.Keyboard.State) :
    Spec.Session.Context := {state := .input e w, env}

inductive Submission (w : Spec.Workspace) (env : Spec.Environment)
    (packed : Spec.Workspace) (s : CPU.State) (m : MachineState) (line : List UInt8) :
    Cycle State → Prop where
  | prompt {a b} (bytes : List UInt8) (ready : Ready packed a b)
      (kept : Preserved s m a b)
      (spec : command w env line = output bytes (.pure (.next (editing w env ⟨.editing, []⟩)))) :
      Submission w env packed s m line (output bytes (.pure (.next (accept [] b))))
  | scanner (sc : Scanner packed line) {u : MachineState}
      (rep : Reader.Result s m textpc%L.directInput sc.state u) :
      Submission w env packed s m line (Console.cycle .terminal sc.gas (.running none u))

/-- Starting at a real prompt, the line reader either completes the
entire cycle including the diagnostic, or reaches the token scanner
with exactly the source selected by the independent input parser. -/
theorem submission {packed s m line t} (ready : Ready packed s m) (ok : LineOK line)
    (sent : Transferred m line t) (w : Spec.Workspace) (env : Spec.Environment) :
    Submission w env packed s m line (Console.cycle .terminal Console.statementSlice (.running none t)) := by
  obtain ⟨pc, g, v, u, dest, enough, run, path⟩ := Reader.read_prompt ready ok sent
  rw [path]
  generalize input : Spec.parseInput line Spec.textKeywords = x at dest
  cases dest with
  | blank work =>
    obtain ⟨a, b, saved, mem, back⟩ := Reader.finish work.toContext run
      (Nat.le_trans (by decide) enough)
    rw [back]
    refine .prompt [] saved mem ?_
    rw [command, input]
    rfl
  | invalid work =>
    obtain ⟨a, b, saved, mem, back⟩ := Reader.rejected work.toContext run
      (Nat.le_trans (by decide) enough)
    rw [back]
    refine .prompt _ saved mem ?_
    rw [command, input]
    rfl
  | @direct v text work sub cursor =>
    exact .scanner ⟨none, text, v, g, work, by simp, sub, cursor, enough, input⟩ run
  | @numbered v text n work bound sub cursor =>
    exact .scanner ⟨some n, text, v, g, work, by simpa using bound, sub, cursor, enough, input⟩ run

end GWBasic.Proofs.Text
