import GWBasic.Session.Protocol
import GWBasic.Session.Engine.Checked

namespace GWBasic.Session.Engine

open Kraken.AArch64 (MachineState)

inductive Device where
  | terminal | file
  deriving DecidableEq

inductive Event where
  | internal
  | write (b : UInt8)
  | clear
  | tick
  | edit
  | notice (tag : Notice)
  | accept
  | close
  deriving Repr, DecidableEq

def event (device : Device) (p : Port) (b : UInt8) : Event :=
  match p with
  | .put => .write b
  | .clear => .clear
  | .tick => .tick
  | .listing => if device = .file then .internal else .tick
  | .edit => if device = .file then .close else .edit
  | .prompt => if device = .file then .close else .internal
  | .integer => if device = .file then .notice .integer else .internal
  | .diagnostic => if device = .file then .notice .diagnostic else .internal
  | .accept => .accept
  | .close => .close

abbrev Transition (σ : Type) := σ → Except String (Event × σ)

/-- Effects occur at the quoted device labels. The CPU executes the
marker RET, so the continuation has exactly the return PC set by BL. -/
def observe (device : Device) (image : Machine.Image) (pc : Int64) (b : UInt8) : Event :=
  match image.ports[pc]? with
  | none => .internal
  | some p => event device p b

def transition (device : Device) (image : Machine.Image) : Transition State := fun s => do
  let some ins := image.code[index s.pc]? | throw "Invalid interpreter PC"
  let some spec := Machine.rule image.labels image.code.size (index s.pc) ins
    | throw "Unsupported command instruction"
  return (observe device image s.pc (byte (s.get .X0)), spec.eval s)

def Machine.transition (device : Device) (image : Image) : Transition MachineState := fun s => do
  let t ← step image s
  return (observe device image s.pc s.data.regs.X0.toUInt8, t)

theorem Machine.transition_correct (device : Device) (g : Checked) {s t}
    (h : Represents s t) (hs : Safe g.image.code.size s) :
    ∃ e s' t', Engine.transition device g.image s = .ok (e, s') ∧
      transition device g.image t = .ok (e, t') ∧
      Represents s' t' ∧ Safe g.image.code.size s' := by
  obtain ⟨ins, fetch, supported⟩ := g.fetch hs
  unfold Engine.supported at supported
  obtain ⟨spec, rule_eq⟩ := Option.isSome_iff_exists.mp supported
  obtain ⟨t', action, rep, safe⟩ := spec.correct s t.data h.data hs g.bounds.2 rfl
  have act : step g.image t = .ok t' := by
    have same : (⟨t.data, s.pc⟩ : MachineState) = t := by rw [← h.pc]
    rw [same] at action
    simpa [step, h.pc, fetch] using action
  have out : t.data.regs.X0.toUInt8 = byte (s.get .X0) := by
    rw [← h.data.vars]
    rfl
  refine ⟨observe device g.image s.pc (byte (s.get .X0)), spec.eval s, t',
    ?_, ?_, rep, safe⟩
  · simp [Engine.transition, fetch, rule_eq]; rfl
  · simp [transition, act, h.pc, out, bind, Except.bind]; rfl

/-- Long internal operations yield cooperatively. A slice boundary always
resumes at the saved PC. It does not impose a program execution limit. -/
def slice : Nat := 2097152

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
    | .ok (.notice tag, t) => .impure (.notice tag) fun _ =>
      advance stepper input running interrupt gas cap t
    | .ok (.clear, t) => .impure .clearScreen fun _ =>
      advance stepper input running interrupt gas cap t
    | .ok (.tick, t) => .impure .checkBreak fun stop =>
      .pure (.next (running cap (if stop then interrupt t else t)))
    | .ok (.accept, t) => .pure (.next (input (cap.getD #[]).toList t))
    | .ok (.close, _) => .pure (.done (.ok ()))

end GWBasic.Session.Engine
