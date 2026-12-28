import GWBasic.Session.Keyboard
import GWBasic.Session.Engine.Run

/-! Low-level simulation witness for the quoted interpreter. The validation
procedures use this model through the instruction-correctness theorem. -/

namespace GWBasic.Session.Model

inductive State where
  | input (editor : Keyboard.State) (work : Engine.State)
  | running (capture : Engine.Capture) (work : Engine.State)

def boot : State := .input Keyboard.boot {}

def accept (line : List UInt8) (w : Engine.State) : State :=
  .input ⟨.editing, line.take capacity⟩ w

def execute := Engine.advance (Engine.transition .terminal Engine.program) accept State.running
  (fun w => { w with pc := Engine.offset 1 }) Engine.slice

def cycle : State → Cycle State
  | .input editor work =>
    if editor.phase = .ready then execute none (Engine.submit work editor.line)
    else resumeInput (fun e => .input e work) (Keyboard.cycle editor)
  | .running cap work => execute cap work

def session : State → Execution := loop cycle

end GWBasic.Session.Model
