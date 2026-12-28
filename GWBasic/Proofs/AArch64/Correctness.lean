import GWBasic.AArch64.Runner
import GWBasic.Proofs.AArch64.Model
import GWBasic.Proofs.AArch64.Keyboard.Correctness

/-! The keyboard is compared with the source-level editor. Commands here
compare a sparse CPU model with Kraken instruction execution. -/

namespace GWBasic.AArch64

open GWBasic.Core GWBasic.Proofs
open Kraken.AArch64 (MachineState)

structure Workspace (s : CPU.State) (t : MachineState) : Prop where
  machine : CPU.Represents s t
  safe : CPU.Safe program.code.size s

theorem Workspace.initial : Workspace {} Machine.initial :=
  ⟨CPU.initial_represents, interpreter.initial⟩

theorem Workspace.submit {s t} (h : Workspace s t) (line : List UInt8) :
    Workspace (CPU.submit s line) (Machine.submit t line) :=
  ⟨CPU.submit_represents h.machine _, CPU.Safe.submit interpreter h.safe _⟩

inductive Represents : Model.State → State → Prop where
  | input {s t w v} (editor : Keyboard.Represents s t) (work : Workspace w v) :
      Represents (.input s w) (.input t v)
  | running {cap w v} (work : Workspace w v) : Represents (.running cap w) (.running cap v)

theorem initial_represents : Represents Model.boot initial :=
  .input Keyboard.initial_represents Workspace.initial

theorem submitted_eq {line : List UInt8} {t : MachineState}
    (h : Keyboard.Editor line t.data) : submitted t = some line := by
  have length : t.data.regs.X19.toNat - 0x600 = line.length := by rw [h.cursor]; omega
  unfold submitted
  have fits := h.bound
  dsimp only
  rw [ite_eq_left (by have := h.cursor; omega), length, Mem.loadBytes]
  have loaded : (List.range line.length).map
      (fun i => t.data.dmem.get? (0x600 + BitVec.ofNat 64 i)) = line.map some := by
    apply List.ext_getElem
    · simp
    intro i _ hi
    rw [List.length_map] at hi
    obtain ⟨b, read, val⟩ := h.buffer i (Nat.lt_of_lt_of_le hi h.bound)
    rw [val hi] at read
    simp only [List.getElem_map, List.getElem_range]
    unfold Keyboard.address Mem.loadBytes at read
    simp at read ⊢
    cases eq : t.data.dmem[1536#64 + BitVec.ofNat 64 i]? <;> simp [eq] at read ⊢
    exact read
  rw [loaded, List.mapM_map]
  simpa using List.mapM_pure (m := Option) (l := line) (f := id)

private theorem accept_spec (line : List UInt8) {w v} (work : Workspace w v) :
    Represents (Model.accept line w) (accept line v) := by
  have bound : (line.take capacity).length ≤ capacity := by
    rw [List.length_take]
    exact Nat.min_le_left _ _
  refine .input ⟨Keyboard.editingPC_eq, bound, ?_, Keyboard.Buffer.prefill bound⟩ work
  change (UInt64.ofNat (0x600 + (line.take capacity).length)).toNat = _
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
  unfold capacity at *
  omega

private theorem editor_spec {w v} (work : Workspace w v)
    {x : Cycle Spec.Keyboard.State} {y : Cycle MachineState} (h : Matches Keyboard.Represents x y) :
    Matches Represents (mapNext (fun e => .input e w) x)
      (mapNext (fun e => .input e v) y) := by
  induction h with
  | next h => exact .next (.input h work)
  | close => exact .close
  | request _ _ ih => exact .request _ ih

/-- Both devices use the same quotation and continuation proof.
Only the device protocol and the state at a yield depend on the caller. -/
theorem advance_spec (device : Device) (R : α → β → Prop)
    (leftIn : List UInt8 → CPU.State → α) (rightIn : List UInt8 → MachineState → β)
    (leftRun : Capture → CPU.State → α) (rightRun : Capture → MachineState → β)
    (accepts : ∀ line {w v}, Workspace w v → R (leftIn line w) (rightIn line v))
    (runs : ∀ cap {w v}, Workspace w v → R (leftRun cap w) (rightRun cap v))
    (gas : Nat) (cap : Capture) {s t} (h : Workspace s t) :
    Matches R
      (advance (CPU.transition device program) leftIn leftRun
        (fun w => { w with pc := offset 1 }) gas cap s)
      (advance (Machine.transition device program) rightIn rightRun
        (fun v => { v with pc := offset 1 }) gas cap t) := by
  induction gas generalizing cap s t with
  | zero => exact .next (runs _ h)
  | succ gas ih =>
    obtain ⟨e, s', t', left, right, machine, safe⟩ :=
      CPU.transition_correct device interpreter h.machine h.safe
    have work : Workspace s' t' := ⟨machine, safe⟩
    change CPU.transition device program s = _ at left
    change Machine.transition device program t = _ at right
    rw [advance, advance, left, right]
    cases e with
    | internal | edit => exact ih _ work
    | write =>
      simp only
      split
      · exact ih _ work
      · exact .request _ fun _ => ih _ work
    | clear | notice => exact .request _ fun _ => ih _ work
    | close => exact .close
    | accept => exact .next (accepts _ work)
    | tick =>
      apply Matches.request
      intro stop
      cases stop with
      | false => exact .next (runs _ work)
      | true =>
        exact .next (runs _ ⟨⟨rfl, machine.data.pc _⟩, safe.atPC interpreter.interrupt⟩)

theorem execute_spec (cap : Capture) {s t} (h : Workspace s t) :
    Matches Represents (Model.execute cap s) (execute cap t) :=
  advance_spec .terminal Represents Model.accept accept Model.State.running State.running
    accept_spec (fun _ {_ _} h => .running h) slice cap h

theorem cycle_spec (s : Model.State) (t : State) (h : Represents s t) :
    Matches Represents (Model.cycle s) (cycle t) := by
  cases h with
  | running work => exact execute_spec _ work
  | @input editor raw w v h work =>
    have pc : Keyboard.PC.decode raw.pc = match editor.phase with
        | .startup => .startup | .ready => .ready | .editing => .editing := by
      rw [h.pc, Keyboard.decode_eq]
      cases editor.phase <;> decide
    rw [Model.cycle, cycle, pc]
    cases phase : editor.phase with
    | startup | editing => exact editor_spec work (Keyboard.cycle_spec _ _ h)
    | ready =>
      have mem := h.memory
      rw [phase] at mem
      have same := submitted_eq (t := raw) (line := editor.line) mem
      simp only [same, ↓reduceIte]
      exact execute_spec none (work.submit _)

theorem model_session_correct {s t} (h : Represents s t) :
    Agree (Model.session s).run (runKraken t).run :=
  agree_of_correspond (loop_correspond cycle_spec h)

theorem model_boot_correct : Agree (Model.session Model.boot).run (runKraken initial).run :=
  model_session_correct initial_represents

theorem runKraken_eq_model (fuel : Nat) :
    (runKraken initial).run fuel = (Model.session Model.boot).run fuel :=
  ((loop_correspond cycle_spec initial_represents fuel fuel).same rfl).symm

end GWBasic.AArch64
