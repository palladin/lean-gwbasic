import GWBasic.Session.Keyboard
import GWBasic.Session.Basic.Execute

/-! The language specification depends only on source semantics and the
effect protocol. The keyboard and BASIC interpreter exchange raw lines. -/

namespace GWBasic.Session

inductive State where
  | input (editor : Keyboard.State) (work : Basic.Workspace)
  | running (work : Basic.State)

def boot : State := .input Keyboard.boot {}

def resumeBasic (s : Basic.State) : State :=
  match s.pending with
  | .input line => .input ⟨.editing, line⟩ s.work
  | _ => .running s

def execute (s : Basic.State) : Cycle State :=
  resumeInput resumeBasic (Basic.step .terminal s)

def cycle : State → Cycle State
  | .input editor work =>
    if editor.phase = .ready then execute (Basic.submit { work } editor.line)
    else resumeInput (fun e => .input e work) (Keyboard.cycle editor)
  | .running s => execute s

def session : State → Execution := loop cycle

end GWBasic.Session
