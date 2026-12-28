import GWBasic.Session.Engine.Run
import GWBasic.Session.AArch64.Input.Runner

namespace GWBasic.Session.AArch64

open Kraken.AArch64 (MachineState)

inductive State where
  | input (editor work : MachineState)
  | running (capture : Engine.Capture) (work : MachineState)

def initial : State := .input Input.initial Engine.Machine.initial

def seedEditor (line : List UInt8) : MachineState :=
  let text := line.take capacity
  { Input.initial with
    pc := Input.phasePC .editing
    data.regs.X19 := UInt64.ofNat (0x600 + text.length)
    data.dmem := Mem.storeBytes Input.initial.data.dmem 0x600 text }

def accept (line : List UInt8) (work : MachineState) : State :=
  .input (seedEditor line) work

/-- Only the active editor bytes cross between the two CPU contexts.
The scanner, storage routines and execution all run in the second one. -/
def submitted (t : MachineState) : Option (List UInt8) :=
  let endPos := t.data.regs.X19.toNat
  if 0x600 ≤ endPos ∧ endPos ≤ 0x600 + capacity then
    Mem.loadBytes t.data.dmem 0x600 (endPos - 0x600)
  else none

def execute := Engine.advance (Engine.Machine.transition .terminal Engine.program)
  accept State.running (fun t => { t with pc := Engine.offset 1 }) Engine.slice

def cycle : State → Cycle State
  | .input editor work =>
    if Input.PC.decode editor.pc = .ready then
      match submitted editor with
      | some line => execute none (Engine.Machine.submit work line)
      | none => .pure (.done (.error (.cpu "Invalid submitted line buffer")))
    else resumeInput (fun e => .input e work) (Input.cycle editor)
  | .running cap work => execute cap work

def runKraken : State → Execution := loop cycle

end GWBasic.Session.AArch64
