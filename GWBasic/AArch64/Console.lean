import GWBasic.AArch64.ProgramFile
import GWBasic.AArch64.Interpreter.TextMode

namespace GWBasic.AArch64.Console

open Core
open Kraken.AArch64 (MachineState)

/-- The upper workspace, above BASIC's 64 KiB, holds interpreter state
and temporary strings. Map the remaining address space for the
interpreter stack. BASIC addresses never index the stack. -/
def workspace : MachineState := {
  pc := 0
  data.regs := { X26 := 65536, SP := 262144 }
  data.dmem := Mem.storeBytes ∅ 0 (List.replicate 262144 0)
}

def initial : State := .input Keyboard.initial workspace

def load (source : Kraken.AArch64.Program) : Except String (Machine.Image × Int64) := do
  let code ← Machine.indexCode source
  let some poll := code.labels.label? "device_inkey" | throw "Missing device_inkey"
  let some ⟨.W64, .RET (.low (.reg .X30) _)⟩ := code.code[index poll]?
    | throw "Expected RET at device_inkey"
  return (code, poll)

def image := load Interpreter.textCode

/-- Read the device and X0 *before* handing the state to the CPU. Keeping
an extra reference to the old machine across a store would force Kraken
to copy its entire memory map at every write. -/
@[noinline] private def stepWith (event : Event) (code : Machine.Image)
    (s : MachineState) : Except String (Event × MachineState) := do
  return (event, ← Machine.step code s)

/-- The polling marker executes RET before its reply is put into X0. -/
def transition (device : Device) (code : Machine.Image) (poll : Int64) :
    Transition MachineState := fun s =>
  let event := if s.pc == poll then .pollKey else observe device code s.pc s.data.regs.X0.toUInt8
  stepWith event code s

def supply (reply : Poll) (t : MachineState) : MachineState :=
  let value := match reply with
    | .idle => 256
    | .byte b => b.toUInt64
    | .closed => 257
  { t with data.regs.X0 := value }

def basicCycle (loaded : Except String (Machine.Image × Int64)) (device : Device)
    (gas : Nat) : State → Cycle State :=
  match loaded with
  | .error msg => fun _ => .pure (.done (.error (.cpu msg)))
  | .ok (code, poll) =>
    cycleUsing (advance (transition device code poll) accept State.running
      (fun t => { t with pc := offset 1 }) supply gas)

/-- Allow a whole text statement between observable interpreter steps.
A single expression can look up many names in a full workspace and
compute successive square roots for fractional exponents. -/
def statementSlice : Nat := 128 * 1024 * 1024

def submitFile (loaded : Except String (Machine.Image × Int64)) : ProgramFile.Drive :=
  fun cap m => basicCycle loaded .terminal statementSlice (.running cap m)

/-- Pending INPUT and LINE INPUT answers go directly to the BASIC CPU,
even if the answer looks exactly like a file command. -/
def enter (loaded : Except String (Machine.Image × Int64)) (gas : Nat)
    (work : MachineState) (line : List UInt8) : Cycle State :=
  let ordinary := fun _ : Unit =>
    basicCycle loaded .terminal gas (.running none (Machine.submit work line))
  if Mem.loadBytes work.data.dmem 876 1 = some [0] then
    ProgramFile.run (submitFile loaded) work line ordinary
  else ordinary ()

def cycleWith (loaded : Except String (Machine.Image × Int64)) (device : Device)
    (gas : Nat) : State → Cycle State
  | .input editor work =>
    if device = .terminal ∧ Keyboard.PC.decode editor.pc = .ready then
      match submitted editor with
      | some line => enter loaded gas work line
      | none => .pure (.done (.error (.cpu "Invalid submitted line buffer")))
    else basicCycle loaded device gas (.input editor work)
  | .running cap work => basicCycle loaded device gas (.running cap work)

def cycle := cycleWith image

def runKraken : State → Execution := loop (cycle .terminal statementSlice)

def batch : Batch.Driver State where
  initial := initial
  submit := submit
  step := cycle .file fileSlice

end GWBasic.AArch64.Console
