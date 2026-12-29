import GWBasic.Spec.Keyboard
import GWBasic.Spec.Execute

/-! The language specification depends only on source semantics and the
effect protocol. The keyboard and BASIC interpreter exchange raw lines. -/

namespace GWBasic.Spec.Session

open GWBasic.Core

inductive State where
  | input (editor : Keyboard.State) (work : Spec.Workspace)
  | answer (editor : Keyboard.State) (state : Spec.State) (request : Request)
  | running (work : Spec.State)

def boot : State := .input Keyboard.boot {}

def resumeBasic (s : Spec.State) : State :=
  match s.pending with
  | .input line => .input ⟨.editing, line⟩ s.work
  | .answer req => .answer ⟨.editing, []⟩ s req
  | _ => .running s

def executeWith (device : Device) (s : Spec.State) : Cycle State :=
  mapNext resumeBasic (Spec.step device s)

def execute := executeWith .terminal

/-- Both devices use the same keyboard editor when INPUT suspends
execution. A reply resumes the saved cursor without parsing a command. -/
def cycleWith (device : Device) : State → Cycle State
  | .input editor work =>
    if editor.phase = .ready then executeWith device (Spec.submit { work } editor.line)
    else mapNext (fun e => .input e work) (Keyboard.cycle editor)
  | .answer editor state request =>
    if editor.phase = .ready then mapNext resumeBasic (receive device state request editor.line)
    else mapNext (fun e => .answer e state request) (Keyboard.cycle editor)
  | .running s => executeWith device s

def cycle := cycleWith .terminal

def run : State → Execution := loop cycle

end GWBasic.Spec.Session
