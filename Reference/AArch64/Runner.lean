import Reference.AArch64.Invariant
import Reference.Language.Effects
import Reference.Language.State
import GWBasic.Proofs.Core.Program

namespace GWBasic.Reference.AArch64

open Kraken.AArch64 (MachineState)

/-- Machine faults are separate from BASIC outcomes and statement fuel exhaustion. -/
inductive MachineFault where
  | cpu (message : String)
  | invalidOpcode (opcode : UInt64)
  | invalidErrorCode (code : UInt64)
  | instructionLimit
  deriving Repr, DecidableEq

instance : ToString MachineFault where
  toString
    | .cpu message => message
    | .invalidOpcode opcode => s!"Invalid BASIC opcode {opcode}"
    | .invalidErrorCode code => s!"Invalid BASIC error code {code}"
    | .instructionLimit => "Kraken exceeded the instruction bound between statements"

abbrev Execution := Program BasicEffect (Except MachineFault Outcome)
abbrev ExecutionTree := Freer BasicEffect (RunResult (Except MachineFault Outcome))

/-- Observe the current instruction before executing it. At emit, X0 still
holds the signed print argument and Kraken will execute RET through X30. -/
def beforeInstruction (s : MachineState) : Program BasicEffect Unit :=
  match PC.decode s.pc with
  | .emit => Program.send (.printInt s.data.regs.X0.toInt64.toInt)
  | .dispatch | .halt | .missing | .badOpcode | .statementError | .internal => pure ()

def statementError (s : MachineState) : Execution :=
  match StatementError.ofCode? s.data.regs.X0.toNat with
  | some err => pure (.ok (.statementError err s.data.regs.X12.toNat))
  | none => pure (.error (.invalidErrorCode s.data.regs.X0))

/-- Execute Kraken instructions up to the next dispatch or exit. -/
def advance (resume : MachineState → Execution) : Nat → MachineState → Execution
  | 0, _ => pure (.error .instructionLimit)
  | remaining + 1, s => do
    beforeInstruction s
    match cpu s with
    | .error msg => return .error (.cpu msg)
    | .ok t =>
      match PC.decode t.pc with
      | .dispatch => resume t
      | .halt => return .ok .halted
      | .missing => return .ok (.undefinedLine t.data.regs.X0.toNat t.data.regs.X12.toNat)
      | .badOpcode => return .error (.invalidOpcode t.data.regs.X9)
      | .statementError => statementError t
      | .emit | .internal => advance resume remaining t

/-- Copying a variable takes 24 instructions. GOTO takes at most nine plus
seven per record. The instruction guard is separate from BASIC statement fuel. -/
def instructionBound (s : MachineState) : Nat := 24 + 7 * s.data.regs.X21.toNat

/-- Interpret BASIC with Kraken starting at `dispatchPC`.
Each statement consumes one unit of program fuel. -/
def interpretKraken : MachineState → Execution :=
  Program.fix body
where
  body self s := do
    Program.send .step
    advance self (instructionBound s) s

/-- The entry CBZ handles an empty listing before the first statement. -/
def runKraken (initial : MachineState) : Nat → ExecutionTree :=
  (advance interpretKraken 1 initial).run

theorem runKraken_entry {program : Listing} {s : MachineState} (h : load program = .ok s) :
    match BasicState.initial? program with
    | none => ∀ n, runKraken s n = .pure (.done (.ok .halted))
    | some state => ∃ t, Represents state t ∧ runKraken s = (interpretKraken t).run := by
  obtain ⟨t, first, ht⟩ := enter_spec h
  cases initial : BasicState.initial? program with
  | none =>
    rw [initial] at ht
    change t.pc = haltPC at ht
    intro n
    simp [runKraken, advance, beforeInstruction, (load_spec h).pc, first, ht, PC.decode_labels]
    rfl
  | some state =>
    rw [initial] at ht
    change Represents state t at ht
    refine ⟨t, ht, ?_⟩
    simp [runKraken, advance, beforeInstruction, (load_spec h).pc, first, ht.pc, PC.decode_labels]

end GWBasic.Reference.AArch64
