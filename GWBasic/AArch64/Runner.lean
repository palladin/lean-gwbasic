import GWBasic.AArch64.Execution
import GWBasic.AArch64.Checked
import GWBasic.AArch64.Keyboard.Runner

namespace GWBasic.AArch64

open GWBasic.Core
open Kraken.AArch64 (MachineState)

inductive State where
  | input (editor work : MachineState)
  | running (capture : Capture) (work : MachineState)

def initial : State := .input Keyboard.initial Machine.initial

def seedEditor (line : List UInt8) : MachineState :=
  let text := line.take capacity
  { Keyboard.initial with
    pc := Keyboard.editingPC
    data.regs.X19 := UInt64.ofNat (0x600 + text.length)
    data.dmem := Mem.storeBytes Keyboard.initial.data.dmem 0x600 text }

def accept (line : List UInt8) (work : MachineState) : State :=
  .input (seedEditor line) work

/-- Only the active editor bytes cross between the two CPU contexts.
The scanner, storage routines and execution all run in the second one. -/
def submitted (t : MachineState) : Option (List UInt8) :=
  let endPos := t.data.regs.X19.toNat
  if 0x600 ≤ endPos ∧ endPos ≤ 0x600 + capacity then
    Mem.loadBytes t.data.dmem 0x600 (endPos - 0x600)
  else none

def executeWith (image : Machine.Image) (device : Device) (gas : Nat) :=
  advance (Machine.transition device image)
    accept State.running (fun t => { t with pc := offset 1 }) (fun _ s => s) gas

def cycleUsing (run : Capture → MachineState → Cycle State) : State → Cycle State
  | .input editor work =>
    if Keyboard.PC.decode editor.pc = .ready then
      match submitted editor with
      | some line => run none (Machine.submit work line)
      | none => .pure (.done (.error (.cpu "Invalid submitted line buffer")))
    else mapNext (fun e => .input e work) (Keyboard.cycle editor)
  | .running cap work => run cap work

def cycleWith (image : Machine.Image) (device : Device) (gas : Nat) : State → Cycle State :=
  cycleUsing (executeWith image device gas)

def execute := executeWith program .terminal slice
def cycle := cycleWith program .terminal slice

def runKraken : State → Execution := loop cycle

end GWBasic.AArch64
