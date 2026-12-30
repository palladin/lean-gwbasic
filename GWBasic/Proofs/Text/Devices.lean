import GWBasic.Proofs.Text.Loader

namespace GWBasic.Proofs.Text

open Core AArch64
open Kraken.AArch64 (MachineState)

variable {code : Machine.Image} {poll : Int64}

/-- The address used by the poll observer is in the extended quotation.
It names a genuine RET through the link register. -/
theorem poll_marker (loaded : Console.image = .ok (code, poll)) :
    code.labels.label? "device_inkey" = some poll ∧
    code.code[index poll]? = some ⟨.W64, .RET (Machine.reg .X30)⟩ := by
  unfold Console.image Console.load at loaded
  generalize Machine.indexCode Interpreter.textCode = linked at loaded
  cases linked with
  | error => contradiction
  | ok c =>
    simp only [bind, Except.bind] at loaded
    split at loaded
    · split at loaded
      · cases loaded
        exact ⟨by assumption, by assumption⟩
      · contradiction
    · contradiction

private theorem ret_step (s : MachineState)
    (ret : code.code[index s.pc]? = some ⟨.W64, .RET (Machine.reg .X30)⟩) :
    Machine.step code s = .ok {s with pc := s.data.regs.X30.toInt64} := by
  rw [Machine.step, ret]
  change @Except.ok String MachineState
    ⟨s.data, Int64.ofInt (s.data.regs.X30.toBitVec.take 64).signed⟩ = _
  simp [BitVec.take, BitVec.signed]

/-- At the marker the CPU runs RET. The device does not choose the
next instruction, modify the stack, or touch the program workspace. -/
theorem poll_transition (loaded : Console.image = .ok (code, poll))
    (device : Device) (s : MachineState) (atPoll : s.pc = poll) :
    Console.transition device code poll s =
      .ok (.pollKey, {s with pc := s.data.regs.X30.toInt64}) := by
  have step := ret_step (code := code) s (by rw [atPoll, (poll_marker loaded).2])
  simp only [Console.transition, atPoll, beq_self_eq_true, ↓reduceIte]
  change ((Machine.step code s).bind fun t => .ok (Event.pollKey, t)) = _
  rw [step]
  rfl

def pollValue : Poll → UInt64
  | .idle => 256
  | .closed => 257
  | .byte b => b.toUInt64

theorem pollValue_injective : Function.Injective pollValue := by
  intro a b eq
  have same := congrArg UInt64.toNat eq
  cases a <;> cases b <;> simp [pollValue] at same ⊢
  all_goals
    first
    | exact same
    | exact UInt8.toNat_inj.mp same
    | rename_i x
      have := x.toNat_lt
      omega

/-- The free continuation receives every byte, idle and EOF. It resumes
at the original return PC, changing only X0 to encode the reply. -/
theorem poll_resume (loaded : Console.image = .ok (code, poll))
    (device : Device) (s : MachineState) (atPoll : s.pc = poll) (gas : Nat) (cap : Capture) :
    let run := advance (Console.transition device code poll) accept State.running
      (fun t => {t with pc := offset 1}) Console.supply
    run (gas + 1) cap s = .impure .pollKey (fun reply =>
      run gas cap {s with pc := s.data.regs.X30.toInt64, data.regs.X0 := pollValue reply}) := by
  dsimp only
  rw [advance, poll_transition loaded device s atPoll]
  exact congrArg (Freer.impure Effect.pollKey) (funext fun reply => by cases reply <;> rfl)

private def linked (s : MachineState) (target : Int64) : MachineState :=
  {s with pc := target, data.regs.X30 := (s.pc + 4).toUInt64}

/-- No instruction other than a marker RET can generate a device event. -/
theorem internal_step (loaded : Console.image = .ok (code, poll))
    (device : Device) (s t : MachineState)
    (different : code.code[index s.pc]? ≠ some ⟨.W64, .RET (Machine.reg .X30)⟩)
    (step : Machine.step code s = .ok t) :
    Console.transition device code poll s = .ok (.internal, t) := by
  have ne : s.pc ≠ poll := fun eq => different (eq.symm ▸ (poll_marker loaded).2)
  have ordinary : code.ports[s.pc]? = none := by
    cases h : code.ports[s.pc]? with
    | none => rfl
    | some p => exact False.elim (different (device_ret loaded h))
  simp only [Console.transition, beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ↓reduceIte,
    observe, ordinary]
  change ((Machine.step code s).bind fun u => .ok (Event.internal, u)) = _
  rw [step]
  rfl

/-- The entry vector transfers to submitLine without producing an event
or changing the freshly copied input, registers, stack or flags. -/
theorem submit_step (loaded : Console.image = .ok (code, poll))
    (device : Device) (s : MachineState) (atEntry : s.pc = 0) :
    Console.transition device code poll s = .ok (.internal, {s with pc := offset 2}) := by
  obtain ⟨fetch, target, _⟩ := entry_vectors loaded
  have branch : code.code[index s.pc]? = some ⟨.W64, .B (.label "submitLine")⟩ := by
    rw [atEntry]
    exact fetch
  apply internal_step loaded device s _ (by rw [branch]; exact nofun)
  rw [Machine.step, branch, ← Kraken.Labels.label!_of_label? target]
  rfl

private theorem call_step (loaded : Console.image = .ok (code, poll))
    (device : Device) (s : MachineState) {name : String} {pc : Int64}
    (bl : code.code[index s.pc]? = some ⟨.W64, .BL (.label name)⟩)
    (target : code.labels.label? name = some pc) :
    Console.transition device code poll s = .ok (.internal, linked s pc) := by
  apply internal_step loaded device s _ (by rw [bl]; exact nofun)
  rw [Machine.step, bl, ← Kraken.Labels.label!_of_label? target]
  change @Except.ok String MachineState
    ⟨{s.data with regs.X30 := UInt64.ofBitVec (BitVec.ofInt 64 (s.pc+4).toBitVec.toInt)},
      @Kraken.Labels.label! code.labels name⟩ = _
  rw [BitVec.ofInt_toInt]
  rfl

/-- Both CPU instructions at a device call, including the precise
byte, the return PC, and preservation of the rest of the machine. -/
theorem port_call (loaded : Console.image = .ok (code, poll)) (device : Device)
    (s : MachineState) (p : Port)
    (bl : code.code[index s.pc]? = some ⟨.W64, .BL (.label p.label)⟩) :
    ∃ t, Console.transition device code poll s = .ok (.internal, t) ∧
      Console.transition device code poll t = .ok (event device p s.data.regs.X0.toUInt8,
        {s with pc := s.pc + 4, data.regs.X30 := (s.pc + 4).toUInt64}) := by
  obtain ⟨pc, target, ne, port⟩ := port_installed loaded p
  refine ⟨linked s pc, call_step loaded device s bl target, ?_⟩
  have step := ret_step (code := code) (linked s pc) (device_ret loaded port)
  simp only [Console.transition, linked, beq_eq_false_iff_ne.mpr ne,
    Bool.false_eq_true, ↓reduceIte, observe, port]
  change ((Machine.step code (linked s pc)).bind fun u =>
    .ok (event device p s.data.regs.X0.toUInt8, u)) = _
  rw [step]
  rfl

/-- A BL at an ordinary instruction site and its marker RET implement
one request. Every branch continues at the instruction following the BL
with the same data memory, flags, stack and all registers except X0/X30. -/
theorem poll_call (loaded : Console.image = .ok (code, poll))
    (device : Device) (s : MachineState)
    (bl : code.code[index s.pc]? = some ⟨.W64, .BL (.label "device_inkey")⟩)
    (gas : Nat) (cap : Capture) :
    let run := advance (Console.transition device code poll) accept State.running
      (fun t => {t with pc := offset 1}) Console.supply
    run (gas + 2) cap s = .impure .pollKey (fun reply =>
      run gas cap {s with pc := s.pc + 4, data.regs.X30 := (s.pc + 4).toUInt64,
                          data.regs.X0 := pollValue reply}) := by
  dsimp only
  rw [advance, call_step loaded device s bl (poll_marker loaded).1]
  exact poll_resume loaded device (linked s poll) rfl gas cap

end GWBasic.Proofs.Text
