import GWBasic.Proofs.Text.Select

/-! Synchronize one completed submission at a prompt. Blank and invalid
lines end the cycle. Other lines reach the first instruction of a
numbered edit or direct statement, after any overflow diagnostics. -/

namespace GWBasic.Proofs.Text

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

structure AtCommand (packed : Spec.Workspace) (s : CPU.State) (m : MachineState)
    (line : List UInt8) where
  scanner : Scanner packed line
  source : Scanning scanner
  selected : Selected source
  before : MachineState
  machine : MachineState
  start : Reader.Result s m textpc%L.scan source.cpu before
  rep : Block.Represents (Interactive.Entry.located (destination scanner) selected.cpu) machine
  kept : CPU.PreservesUpper before.data machine.data

namespace AtCommand

variable {packed s m line}

def spec (c : AtCommand packed s m line) (w : Spec.Workspace) (env : Spec.Environment) :=
  Spec.Session.submitInput .terminal env (Spec.submit {work := w} line) (classified c.scanner)

def run (c : AtCommand packed s m line) :=
  Console.cycle .terminal c.selected.gas (.running none c.machine)

theorem low (c : AtCommand packed s m line) (i : Nat) (lo : 256 ≤ i) (hi : i < 61440)
    (frame : i ≠ 877) : c.selected.cpu.read (.ofNat 64 i) = s.read (.ofNat 64 i) :=
  (c.selected.low i lo hi).trans (c.start.memory.low i lo (by omega) frame)

end AtCommand

inductive Dispatch (w : Spec.Workspace) (env : Spec.Environment)
    (packed : Spec.Workspace) (s : CPU.State) (m : MachineState) (line : List UInt8) :
    Cycle Spec.Session.Context → Cycle State → Prop where
  | prompt {a b} (msg : List UInt8) (ready : Ready packed a b) (kept : Preserved s m a b) :
      Dispatch w env packed s m line
        (output msg (.pure (.next (editing w env ⟨.editing, []⟩))))
        (output msg (.pure (.next (accept [] b))))
  | selected (c : AtCommand packed s m line) :
      Dispatch w env packed s m line
        (output (warnings (tokens c.scanner).2) (c.spec w env))
        (output (warnings (tokens c.scanner).2) c.run)

/-- All submitted lines at any represented prompt. The conclusion
retains both continuations and the exact unused machine fuel. -/
theorem dispatch {packed s m line} (ready : Ready packed s m) (ok : LineOK line)
    (w : Spec.Workspace) (env : Spec.Environment) :
    Dispatch w env packed s m line (command w env line)
      (Console.cycle .terminal Console.statementSlice (.running none (Machine.submit m line))) := by
  generalize run : Console.cycle .terminal Console.statementSlice (.running none (Machine.submit m line)) = y
  have step := submission ready ok (submit_transfers m ok) w env
  rw [run] at step
  cases step with
  | scanner sc rep =>
    obtain ⟨next, u, result, path⟩ := trim sc ok rep
    obtain ⟨p, b, state, kept, scanned⟩ := pack next result.rep
    obtain ⟨q, v, rep, upper, path'⟩ := select p state
    rw [path, scanned, path', warnings_spec sc]
    exact .selected ⟨sc, next, q, u, v, result, rep, kept.trans upper⟩
  | prompt bytes next kept spec =>
    rw [spec]
    exact .prompt bytes next kept

end GWBasic.Proofs.Text
