import GWBasic.AArch64.Instructions
import GWBasic.AArch64.Runner

namespace GWBasic.AArch64

open Kraken.AArch64 (MachineState MachineData)
open Instr

attribute [local simp] beforeInstruction PC.decode List.lookup_cons
  dispatch_addr emit_addr halt_addr missing_addr badOpcode_addr
  cpu_cmp_print cpu_cmp_goto cpu_cmp_end cpu_beq_print cpu_beq_goto cpu_beq_end cmp_z

@[local simp] private theorem cmp_regs (a b : Word) (d : MachineData) :
    (cmp d a b).regs = d.regs := rfl

variable (k : MachineState → Execution) (gas : Nat) (d : MachineData)

/-- Fetch the opcode and operand from the current record. -/
theorem advance_fetch (op arg : Word)
    (hop : Reads d (d.regs.X19.toBitVec + 8) op)
    (harg : Reads d (d.regs.X19.toBitVec + 16) arg) :
    advance k (gas + 2) ⟨d, dispatchPC⟩ =
      advance k gas ⟨operand (opcode d op) arg, 0x40c⟩ := by
  have ha := cpu_operand (opcode d op) arg harg
  simp (config := {decide := true}) [advance, cpu_opcode d op hop, ha]

def testOp (d : MachineData) (op : Opcode) : MachineData :=
  cmp d d.regs.X9.toBitVec op.word

theorem dispatch_print (op : d.regs.X9.toBitVec = Opcode.print.word) :
    advance k (gas + 2) ⟨d, 0x40c⟩ =
      advance k gas ⟨testOp d .print, 0x428⟩ := by
  simp (config := {decide := true}) [advance, op, Opcode.word, testOp]

theorem dispatch_goto (op : d.regs.X9.toBitVec = Opcode.goto.word) :
    advance k (gas + 4) ⟨d, 0x40c⟩ =
      advance k gas ⟨testOp (testOp d .print) .goto, 0x438⟩ := by
  simp (config := {decide := true}) [advance, op, Opcode.word, testOp]

theorem dispatch_end (op : d.regs.X9.toBitVec = Opcode.endProgram.word) :
    advance k (gas + 6) ⟨d, 0x40c⟩ = pure (.ok .halted) := by
  simp (config := {decide := true}) [advance, op, Opcode.word]

theorem print_return :
    advance k (gas + 5) ⟨d, 0x428⟩ = (do
      Program.send (.printInt d.regs.X0.toInt64.toInt)
      advance k gas ⟨decr (incr (link d)), executable.startAddr⟩) := by
  simp (config := {decide := true}) [advance, cpu_bl, cpu_ret, cpu_print_incr,
    cpu_print_decr, cpu_back, entry_addr]
  rfl

theorem print_entry :
    advance k (gas + 1) ⟨d, executable.startAddr⟩ =
      if d.regs.X22 = 0 then pure (.ok .halted) else k ⟨d, dispatchPC⟩ := by
  rw [advance, cpu_entry]
  by_cases h : d.regs.X22 = 0 <;> simp (config := {decide := true}) [entry_addr, h]

theorem goto_start :
    advance k (gas + 2) ⟨d, 0x438⟩ = advance k gas ⟨count (base d), 0x440⟩ := by
  simp (config := {decide := true}) [advance, cpu_base, cpu_count]

theorem search_empty (empty : d.regs.X22 = 0) :
    advance k (gas + 1) ⟨d, 0x440⟩ = pure (.ok (.undefinedLine d.regs.X0.toNat)) := by
  simp (config := {decide := true}) [advance, cpu_search, empty]

def testLine (d : MachineData) (w : Word) : MachineData :=
  cmp (line d w) w d.regs.X0.toBitVec

theorem search_line (w : Word) (more : d.regs.X22 ≠ 0)
    (read : Reads d d.regs.X19.toBitVec w) :
    advance k (gas + 4) ⟨d, 0x440⟩ =
      if w = d.regs.X0.toBitVec then k ⟨testLine d w, dispatchPC⟩
      else advance k gas ⟨testLine d w, 0x450⟩ := by
  have r10 (x : Word) : (line d x).regs.X10.toBitVec = x := rfl
  have r0 (x : Word) : (line d x).regs.X0 = d.regs.X0 := rfl
  split <;> rename_i h <;> simp (config := {decide := true}) [advance, cpu_search,
    more, cpu_line d w read, cpu_cmp_line, cpu_found, r10, r0, h, testLine]

theorem search_retry :
    advance k (gas + 3) ⟨d, 0x450⟩ =
      advance k gas ⟨decr (incr d), 0x440⟩ := by
  simp (config := {decide := true}) [advance, cpu_search_incr, cpu_search_decr, cpu_retry]

end GWBasic.AArch64
