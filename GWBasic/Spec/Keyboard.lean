import GWBasic.Core.Execution

/-! The line editor yields at .ready, leaving the submitted bytes intact
for the command interpreter. -/

namespace GWBasic.Spec.Keyboard

open GWBasic.Core

inductive Phase where
  | startup
  | ready
  | editing
  deriving Repr, DecidableEq

structure State where
  phase : Phase
  line : List UInt8
  deriving Repr, DecidableEq

def boot : State := ⟨.startup, []⟩

/-- Editing at the end of one ASCII line. The echo uses BS, space, BS
to erase a character on a serial terminal. A full buffer rings the bell. -/
def edit (line : List UInt8) : Key → Cycle State
  | .eof => .pure (.done (.ok ()))
  | .enter => output [13, 10] (.pure (.next ⟨.ready, line⟩))
  | .backspace =>
    if line.length = 0 then .pure (.next ⟨.editing, line⟩)
    else output [8, 32, 8] (.pure (.next ⟨.editing, line.dropLast⟩))
  | .text byte _ =>
    if line.length < capacity then
      output [byte] (.pure (.next ⟨.editing, line ++ [byte]⟩))
    else output [7] (.pure (.next ⟨.editing, line⟩))

def prompt : Cycle State := output [79, 107, 13, 10] (.pure (.next ⟨.editing, []⟩))

def cycle : State → Cycle State
  | ⟨.startup, _⟩ => clear (output banner prompt)
  | ⟨.ready, _⟩ => .pure (.done (.ok ()))
  | ⟨.editing, line⟩ => .impure .readKey (edit line)

end GWBasic.Spec.Keyboard
