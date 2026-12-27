import GWBasic.Session.Protocol
import GWBasic.Session.Engine.Interpreter
import GWBasic.Session.Engine.Machine

namespace GWBasic.Session.Engine

open Kraken.AArch64 (MachineState)

inductive Event where
  | internal
  | write (b : UInt8)
  | clear
  | tick
  | edit
  | accept
  | close
  deriving Repr, DecidableEq

def event (p : Port) (b : UInt8) : Event :=
  match p with
  | .put => .write b
  | .clear => .clear
  | .tick => .tick
  | .edit => .edit
  | .accept => .accept
  | .close => .close

abbrev Transition (σ : Type) := σ → Except String (Event × σ)

def transition (code : Graph) : Transition State := fun s => do
  let t ← step code s
  let some p := port? t.pc | return (.internal, t)
  return (event p (byte (t.get .out)), eval t (.ret .lr))

def Machine.transition (image : Machine.Image) : Transition MachineState := fun s => do
  let t ← Machine.step image s
  let some p := port? t.pc | return (.internal, t)
  let r ← Machine.cpu t (Machine.wide (.RET Kraken.AArch64.XReg.X30))
  return (event p t.data.regs.X0.toUInt8, r)

def Machine.image := Machine.assemble program

/-- Long internal operations yield cooperatively. A slice boundary always
resumes at the saved PC. It does not impose a program execution limit. -/
def slice : Nat := 1048576

/-- Only EDIT output goes back into the keyboard buffer. The array gives
constant-time capacity checks and survives a slice boundary. -/
abbrev Capture := Option (Array UInt8)

def advance (stepper : Transition σ) (input : List UInt8 → σ → τ)
    (running : Capture → σ → τ) (interrupt : σ → σ) : Nat → Capture → σ → Cycle τ
  | 0, cap, s => .pure (.next (running cap s))
  | gas + 1, cap, s =>
    match stepper s with
    | .error msg => .pure (.done (.error (.cpu msg)))
    | .ok (.internal, t) => advance stepper input running interrupt gas cap t
    | .ok (.edit, t) => advance stepper input running interrupt gas (some #[]) t
    | .ok (.write b, t) =>
      if cap.any (fun bs => bs.size ≥ capacity) then
        advance stepper input running interrupt gas cap t
      else .impure (.writeByte b) fun _ =>
        advance stepper input running interrupt gas (cap.map (·.push b)) t
    | .ok (.clear, t) => .impure .clearScreen fun _ =>
      advance stepper input running interrupt gas cap t
    | .ok (.tick, t) => .impure .checkBreak fun stop =>
      .pure (.next (running cap (if stop then interrupt t else t)))
    | .ok (.accept, t) => .pure (.next (input (cap.getD #[]).toList t))
    | .ok (.close, _) => .pure (.done (.ok ()))

end GWBasic.Session.Engine
