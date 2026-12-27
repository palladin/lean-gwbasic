import GWBasic.Session.AArch64.Code
import GWBasic.Session.Spec

namespace GWBasic.Session.AArch64

open Kraken.AArch64 (MachineState MachineData)

def initial : MachineState := {
  pc := executable.startAddr
  data := {
    regs := { X19 := UInt64.ofNat (0x700 + banner.length), X20 := 0x700 }
    dmem := Mem.storeBytes (Mem.storeBytes ∅ 0x700 banner) 0x600 (List.replicate capacity 0)
  }
}

def cpu (s : MachineState) : Except String MachineState :=
  (Kraken.AArch64.Executable.step executable s .done).run 0

/-- Keyboard ABI. The end-of-input sentinel is outside the byte range. -/
def keyCode : Key → UInt64
  | .eof => 256
  | .backspace => 8
  | .enter => 13
  | .text b _ => b.toUInt64

def answer (s : MachineState) (key : Key) : MachineState :=
  { s with data.regs.X0 := keyCode key }

/-- A device call only transports one value. Kraken executes both the
BL and RET instructions, including X30. -/
def after (next : MachineState → Cycle MachineState) :
    Except String MachineState → Cycle MachineState
  | .error msg => .pure (.done (.error (.cpu msg)))
  | .ok t =>
    match PC.decode t.pc with
    | .startup | .ready | .editing => .pure (.next t)
    | .closed => .pure (.done (.ok ()))
    | .readKey => .impure .readKey fun key => next (answer t key)
    | .putByte => .impure (.writeByte t.data.regs.X0.toUInt8) fun _ => next t
    | .clearScreen => .impure .clearScreen fun _ => next t
    | .internal => next t

/-- Stop at the next phase boundary. -/
def advance : Nat → MachineState → Cycle MachineState
  | 0, _ => .pure (.done (.error .instructionLimit))
  | gas + 1, s => after (advance gas) (cpu s)

/-- The banner loop costs eleven instructions per byte. Each skipped
space in a command costs eight. Editing a single key takes at most 20. -/
def cycle (s : MachineState) : Cycle MachineState :=
  let bound := match PC.decode s.pc with
    | .startup => 11 * banner.length + 23
    | .ready => 8 * capacity + 64
    | _ => 20
  advance bound s

def runKraken : MachineState → Execution := loop cycle

end GWBasic.Session.AArch64
