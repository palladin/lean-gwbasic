import GWBasic.Spec.Keyboard
import GWBasic.Spec.Execute

/-! The language specification depends only on source semantics and the
effect protocol. The keyboard and BASIC interpreter exchange raw lines. -/

namespace GWBasic.Spec.Session

open GWBasic.Core

inductive State where
  | input (editor : Keyboard.State) (work : Spec.Workspace)
  | running (work : Spec.State)

def boot : State := .input Keyboard.boot {}

def resumeBasic (s : Spec.State) : State :=
  match s.pending with
  | .input line => .input ⟨.editing, line⟩ s.work
  | _ => .running s

def execute (s : Spec.State) : Cycle State :=
  mapNext resumeBasic (Spec.step .terminal s)

def cycle : State → Cycle State
  | .input editor work =>
    if editor.phase = .ready then execute (Spec.submit { work } editor.line)
    else mapNext (fun e => .input e work) (Keyboard.cycle editor)
  | .running s => execute s

def run : State → Execution := loop cycle

end GWBasic.Spec.Session
