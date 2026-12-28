import Reference.AArch64.Instructions
import Reference.AArch64.Runner

namespace GWBasic.Reference.AArch64

open Kraken.AArch64 (MachineState MachineData)
open Instr

attribute [local simp] beforeInstruction PC.decode List.lookup_cons
  dispatch_addr emit_addr halt_addr missing_addr badOpcode_addr statementError_addr
  cpu_cmp_print cpu_cmp_goto cpu_cmp_end cpu_beq_print cpu_beq_goto cpu_beq_end cmp_z

@[local simp] private theorem cmp_regs (a b : Word) (d : MachineData) :
    (cmp d a b).regs = d.regs := rfl

variable (k : MachineState → Execution) (gas : Nat) (d : MachineData)

/-- Fetch the line and opcode together, then the operand. -/
theorem advance_fetch (src op arg : Word)
    (hsrc : Reads d d.regs.X19.toBitVec src)
    (hop : Reads d (d.regs.X19.toBitVec + 8) op)
    (harg : Reads d (d.regs.X19.toBitVec + 16) arg) :
    advance k (gas + 2) ⟨d, dispatchPC⟩ =
      advance k gas ⟨operand (header d src op) arg, 0x40c⟩ := by
  have ha := cpu_operand (header d src op) arg harg
  simp (config := {decide := true}) [advance, cpu_header d src op hsrc hop, ha]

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
    advance k (gas + 2) ⟨d, 0x428⟩ = (do
      Program.send (.printInt d.regs.X0.toInt64.toInt)
      advance k gas ⟨link d, 0x42c⟩) := by
  simp (config := {decide := true}) [advance, cpu_bl, cpu_ret]
  rfl

theorem advance_next :
    advance k (gas + 3) ⟨d, 0x42c⟩ =
      advance k gas ⟨decr (incr d), executable.startAddr⟩ := by
  simp (config := {decide := true}) [advance, cpu_print_incr, cpu_print_decr, cpu_back, entry_addr]

theorem advance_entry :
    advance k (gas + 1) ⟨d, executable.startAddr⟩ =
      if d.regs.X22 = 0 then pure (.ok .halted) else k ⟨d, dispatchPC⟩ := by
  rw [advance, cpu_entry]
  by_cases h : d.regs.X22 = 0 <;> simp (config := {decide := true}) [entry_addr, h]

theorem goto_start :
    advance k (gas + 2) ⟨d, 0x438⟩ = advance k gas ⟨count (base d), 0x440⟩ := by
  simp (config := {decide := true}) [advance, cpu_base, cpu_count]

theorem search_empty (empty : d.regs.X22 = 0) :
    advance k (gas + 1) ⟨d, 0x440⟩ =
      pure (.ok (.undefinedLine d.regs.X0.toNat d.regs.X12.toNat)) := by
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

/-- The extra instructions are reached after the original three tests fail. -/
def extended (d : MachineData) := testOp (testOp (testOp d .print) .goto) .endProgram

theorem dispatch_extended
    (n1 : d.regs.X9.toBitVec ≠ Opcode.print.word)
    (n2 : d.regs.X9.toBitVec ≠ Opcode.goto.word)
    (n3 : d.regs.X9.toBitVec ≠ Opcode.endProgram.word) :
    advance k (gas + 7) ⟨d, 0x40c⟩ = advance k gas ⟨extended d, 0x46c⟩ := by
  simp (config := {decide := true}) [advance, n1, n2, n3, cpu_extended, extended, testOp]

theorem print_var (op : d.regs.X9.toBitVec = Opcode.printVar.word)
    (w : Word) (read : Reads d d.regs.X0.toBitVec w) :
    advance k (gas + 4) ⟨d, 0x46c⟩ =
      advance k gas ⟨operand (testOp d .printVar) w, 0x428⟩ := by
  have load := cpu_print_load (testOp d .printVar) w read
  simp (config := {decide := true}) [advance, cpu_cmp_var, cpu_beq_var, op, testOp] at load ⊢
  simp (config := {decide := true}) [load, cpu_print_var]

def testAssign (d : MachineData) : MachineData :=
  let t := mask (testOp d .printVar) 7
  cmp t t.regs.X11.toBitVec 5

def testCopy (d : MachineData) : MachineData :=
  let t := testAssign d
  cmp t t.regs.X11.toBitVec 6

@[local simp] private theorem mask_X11 (d : MachineData) (bits : Word) :
    (mask d bits).regs.X11.toBitVec = d.regs.X9.toBitVec &&& bits := rfl

theorem assign_literal (op : d.regs.X9.toBitVec ≠ Opcode.printVar.word)
    (tag : d.regs.X9.toBitVec &&& 7#64 = 5) :
    advance k (gas + 5) ⟨d, 0x46c⟩ = advance k gas ⟨testAssign d, 0x48c⟩ := by
  simp (config := {decide := true}) [advance, cpu_cmp_var, cpu_beq_var, op, cpu_tag,
    cpu_cmp_assign, cpu_beq_assign, testAssign, testOp, tag]

theorem assign_variable (op : d.regs.X9.toBitVec ≠ Opcode.printVar.word)
    (tag : d.regs.X9.toBitVec &&& 7#64 = 6)
    (w : Word) (read : Reads d d.regs.X0.toBitVec w) :
    advance k (gas + 8) ⟨d, 0x46c⟩ = advance k gas ⟨operand (testCopy d) w, 0x48c⟩ := by
  have load := cpu_copy_load (testCopy d) w read
  simp (config := {decide := true}) [advance, cpu_cmp_var, cpu_beq_var, op, cpu_tag,
    cpu_cmp_assign, cpu_beq_assign, cpu_cmp_copy, cpu_other, testCopy, testAssign,
    testOp, tag] at load ⊢
  simp (config := {decide := true}) [load]

theorem store_variable (dest : Variable) (old : Word)
    (addr : d.regs.X9.toBitVec &&& ~~~7 = slot dest) (h : Reads d (slot dest) old) :
    advance k (gas + 3) ⟨d, 0x48c⟩ =
      advance k gas ⟨writeSlot (mask d (~~~7)) dest d.regs.X0.toBitVec, 0x42c⟩ := by
  have store := cpu_store (mask d (~~~7)) dest old addr h
  simp at store
  simp (config := {decide := true}) [advance, cpu_dest, store, cpu_store_next]
  rfl

def testSkip (d : MachineData) := testOp (testCopy d) .skip

@[local simp] private theorem mask_X9 (d : MachineData) (bits : Word) :
    (mask d bits).regs.X9 = d.regs.X9 := rfl

attribute [local simp] cpu_cmp_var cpu_beq_var cpu_tag cpu_cmp_assign cpu_beq_assign
  cpu_cmp_copy cpu_other cpu_cmp_skip cpu_beq_skip

theorem skip_statement (op : d.regs.X9.toBitVec = Opcode.skip.word) :
    advance k (gas + 9) ⟨d, 0x46c⟩ = advance k gas ⟨testSkip d, 0x42c⟩ := by
  simp (config := {decide := true}) [advance, op, testSkip, testCopy, testAssign,
    testOp, Opcode.word]

theorem invalid_statement (op : d.regs.X9.toBitVec = Opcode.invalid.word) (err : StatementError)
    (code : StatementError.ofCode? d.regs.X0.toNat = some err) :
    advance k (gas + 11) ⟨d, 0x46c⟩ = pure (.ok (.statementError err d.regs.X12.toNat)) := by
  simp (config := {decide := true}) [advance, op, Opcode.word, cpu_cmp_invalid,
    cpu_bad_opcode, statementError, mask, code]

end GWBasic.Reference.AArch64
