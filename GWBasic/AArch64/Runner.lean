import GWBasic.AArch64.Invariant
import GWBasic.Language.Effects
import GWBasic.Language.State
import GWBasic.Semantics.Program

namespace GWBasic.AArch64

open Kraken.AArch64 (MachineState)

-- Keep machine faults distinct from BASIC errors and the requested statement limit.
private abbrev Execution := Program BasicEffect (Except String Outcome)

/-- Execute Kraken instructions up to the next dispatch or exit. At the static
print call, expose the signed argument and let Kraken execute RET through X30. -/
private def advance (resume : MachineState → Execution) : Nat → MachineState → Execution
  | 0, _ => pure (.error "Kraken exceeded the instruction bound between statements")
  | remaining + 1, s => do
    if s.pc == emitPC then
      Program.send (.printInt s.data.regs.X0.toInt64.toInt)
    match cpu s with
    | .error msg => return .error msg
    | .ok t =>
      if t.pc == dispatchPC then resume t
      else if t.pc == haltPC then return .ok .halted
      else if t.pc == missingPC then return .ok (.undefinedLine t.data.regs.X0.toNat)
      else if t.pc == badOpcodePC then return .error s!"Invalid BASIC opcode {t.data.regs.X9}"
      else advance resume remaining t

/-- Start at a statement boundary. Each dispatch consumes one unit of program
fuel. PRINT uses ten instructions, and GOTO uses at most nine plus seven per
record in its search. Exceeding that bound is a machine fault. -/
def fromDispatch : MachineState → Program BasicEffect (Except String Outcome) :=
  Program.fix fun self s => do
    Program.send .step
    advance self (10 + 7 * s.data.regs.X21.toNat) s

/-- The entry CBZ handles an empty listing before the first statement. -/
def runKraken (initial : MachineState) :
    Nat → Freer BasicEffect (RunResult (Except String Outcome)) :=
  (advance fromDispatch 1 initial).run

theorem runKraken_entry {program : Listing} {s : MachineState} (h : load program = .ok s) :
    match BasicState.initial? program with
    | none => ∀ n, runKraken s n = .pure (.done (.ok .halted))
    | some state => ∃ t, Represents state t ∧ runKraken s = (fromDispatch t).run := by
  obtain ⟨t, first, ht⟩ := enter_spec h
  have entry : s.pc ≠ emitPC := by
    rw [(load_spec h).pc]
    unfold emitPC Kraken.Labels.label! Kraken.Executable.labels
    rw [Kraken.Executable.withAddresses_eq_mapIdx]
    decide
  cases initial : BasicState.initial? program with
  | none =>
    rw [initial] at ht
    have separate : haltPC ≠ dispatchPC := by
      unfold haltPC dispatchPC Kraken.Labels.label! Kraken.Executable.labels
      rw [Kraken.Executable.withAddresses_eq_mapIdx]
      decide
    change t.pc = haltPC at ht
    intro n
    simp [runKraken, advance, entry, first, ht, separate]
    rfl
  | some state =>
    rw [initial] at ht
    change Represents state t at ht
    refine ⟨t, ht, ?_⟩
    simp [runKraken, advance, entry, first, ht.pc]

end GWBasic.AArch64
