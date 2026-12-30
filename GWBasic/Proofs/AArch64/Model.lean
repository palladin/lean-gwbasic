import GWBasic.Spec.Keyboard
import GWBasic.Proofs.AArch64.Transition

/-! Low-level simulation witness for the quoted interpreter. The validation
procedures use this model through the instruction-correctness theorem. -/

namespace GWBasic.AArch64.Model

open GWBasic.Core

inductive State where
  | input (editor : Spec.Keyboard.State) (work : CPU.State)
  | running (capture : Capture) (work : CPU.State)

def boot : State := .input Spec.Keyboard.boot {}

def accept (line : List UInt8) (w : CPU.State) : State :=
  .input ⟨.editing, line.take capacity⟩ w

def executeWith (image : Machine.Image) (device : Device) (gas : Nat) :=
  advance (CPU.transition device image) accept State.running
    (fun w => { w with pc := offset 1 }) (fun _ s => s) gas

def cycleWith (image : Machine.Image) (device : Device) (gas : Nat) : State → Cycle State
  | .input editor work =>
    if editor.phase = .ready then executeWith image device gas none (CPU.submit work editor.line)
    else mapNext (fun e => .input e work) (Spec.Keyboard.cycle editor)
  | .running cap work => executeWith image device gas cap work

def execute := executeWith program .terminal slice
def cycle := cycleWith program .terminal slice

def session : State → Execution := loop cycle

end GWBasic.AArch64.Model
