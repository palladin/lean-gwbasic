import GWBasic.Proofs.Text.Observation
import GWBasic.Proofs.Text.Editor
import GWBasic.Proofs.Text.Loader

namespace GWBasic.Proofs.Text

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

private theorem map_map {A B C : Type} (f : A → B) (g : B → C) (x : Cycle A) :
    mapNext g (mapNext f x) = mapNext (fun a => g (f a)) x := by
  induction x with
  | pure r => cases r <;> rfl
  | impure op _ ih => exact congrArg (Freer.impure op) (funext ih)

/-- The saved context is preserved across each keyboard cycle. -/
inductive Waiting where
  | prompt (w : Spec.Workspace)
  | answer (s : Spec.State) (req : Spec.Request)

def Waiting.frame : Waiting → Spec.Keyboard.State → Spec.Session.State
  | .prompt w, e => .input e w
  | .answer s req, e => .answer e s req

def Waiting.enter (w : Waiting) (ctx : Spec.Session.Context) (e : Spec.Keyboard.State) :
    Spec.Session.Context :=
  {ctx with state := w.frame e}

private theorem spec_edit (w : Waiting) (ctx : Spec.Session.Context)
    (s : Spec.Keyboard.State) (active : s.phase ≠ .ready) :
    Spec.Session.transition .terminal (w.enter ctx s) =
      mapNext (w.enter ctx) (Spec.Keyboard.cycle s) := by
  rcases s with ⟨phase, line⟩
  change phase ≠ .ready at active
  cases phase with
  | ready => contradiction
  | startup | editing =>
    cases w <;> simp only [Waiting.enter, Waiting.frame, Spec.Session.transition,
      Spec.Session.cycleWith, reduceCtorEq, ↓reduceIte, map_map] <;> rfl

private theorem decode_ready {s t} (rep : Keyboard.Represents s t) :
    Keyboard.PC.decode t.pc = .ready ↔ s.phase = .ready := by
  rw [rep.pc, Keyboard.decode_eq]
  cases s.phase <;> decide

abbrev Image := Except String (Machine.Image × Int64)

variable (p : Image)

/-- Execution after the first carriage return, including the scanner,
dispatch, BASIC execution, and any subsequent prompts and replies. -/
def Submitted (line : List UInt8) : Prop :=
  Same (resume Spec.Session.runText
      (Spec.Session.transition .terminal {state := .input ⟨.ready, line⟩ {}}))
    (resume (loop (Console.cycleWith p .terminal Console.statementSlice))
      (Console.enter p Console.statementSlice Console.workspace line))

section
variable (loaded : p.isOk = true)
include loaded

theorem console_editor (w : Waiting) (ctx : Spec.Session.Context) (work : MachineState) :
    Editor (Spec.Session.transition .terminal) (Console.cycleWith p .terminal Console.statementSlice)
      (w.enter ctx) (fun e => .input e work) := by
  refine ⟨spec_edit w ctx, ?_⟩
  intro s t rep active
  obtain _ | ⟨code, poll⟩ := p
  · contradiction
  simp only [Console.cycleWith, Console.basicCycle, cycleUsing, decode_ready rep, active, and_false, ↓reduceIte]

theorem submit_eq (work : MachineState) (line : List UInt8) {t : MachineState}
    (rep : Keyboard.Represents ⟨.ready, line⟩ t) :
    Console.cycleWith p .terminal Console.statementSlice (.input t work) =
      Console.enter p Console.statementSlice work line := by
  have sent := submitted_eq (t := t) (line := line) rep.memory
  have atReady := (decode_ready rep).mpr rfl
  obtain _ | ⟨code, poll⟩ := p
  · contradiction
  simp only [Console.cycleWith, atReady, sent, and_self, ↓reduceIte]

theorem boot_iff_submitted :
    Agree (Spec.Session.runText {}).run
      (loop (Console.cycleWith p .terminal Console.statementSlice) Console.initial).run ↔
      ∀ line, LineOK line → Submitted p line := by
  have editor := console_editor p loaded (.prompt {}) {} Console.workspace
  apply editor_iff editor _ (Submitted p)
  · intro line t rep
    unfold Submitted Spec.Session.runText
    rw [agree_iff_resume]
    change Same _ (resume _ (Console.cycleWith p .terminal Console.statementSlice (.input t Console.workspace))) ↔ _
    rw [submit_eq p loaded _ _ rep]
    rfl
  · intro a b eq
    simpa [Waiting.enter, Waiting.frame] using eq

end

/-- Loading and arbitrary editing up to the first Enter are proved
for the actual extended quotation. Submission includes all later replies. -/
theorem correct_iff_submitted :
    Correct ↔ ∀ line, LineOK line → Submitted Console.image line :=
  boot_iff_submitted Console.image image_ok

end GWBasic.Proofs.Text
