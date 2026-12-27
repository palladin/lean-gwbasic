import Std.Tactic.BVDecide
import GWBasic.AArch64.Cursor

namespace GWBasic.AArch64

open Kraken.AArch64 (MachineData)

/-! Reduce each instruction used by a well-formed listing against the fixed
Kraken executable. The PCs below are checked against the assembled code. -/

namespace Instr

def opcode (d : MachineData) (w : Word) : MachineData := { d with regs.X9 := .ofBitVec w }
def operand (d : MachineData) (w : Word) : MachineData := { d with regs.X0 := .ofBitVec w }
def line (d : MachineData) (w : Word) : MachineData := { d with regs.X10 := .ofBitVec w }
def cmp (d : MachineData) (x y : Word) : MachineData :=
  { d with status := Kraken.AArch64.StatusFlags.subs (x - y) x y }
def link (d : MachineData) : MachineData := { d with regs.X30 := 0x42c }
def incr (d : MachineData) : MachineData := { d with regs.X19 := d.regs.X19 + 24 }
def decr (d : MachineData) : MachineData := { d with regs.X22 := d.regs.X22 - 1 }
def base (d : MachineData) : MachineData := { d with regs.X19 := d.regs.X20 }
def count (d : MachineData) : MachineData := { d with regs.X22 := d.regs.X21 }

private theorem run_load {d : MachineData} {addr word : Word} (h : Reads d addr word)
    (k : Word → MachineData → Kraken.AArch64.Effects) :
    (d.load addr .W64 k).run 0 = (k word d).run 0 := by
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  change Mem.loadBytes d.dmem addr Kraken.AArch64.MemWidth.W64.bytes = some bs at hb
  rw [hb]
  dsimp only
  split <;> rfl

local macro "fetch_cpu" : tactic => `(tactic|
  (unfold cpu Kraken.AArch64.Executable.step Kraken.Executable.directivesAtAddress
     Kraken.Executable.labels
   rw [Kraken.Executable.withAddresses_eq_mapIdx]))

/-- All three LDRs read a word at a fixed offset from the cursor. -/
private theorem run_ldr (d : MachineData) (p : Std.Rco Int64) (off next : Int64)
    (write : MachineData → Word → MachineData) (w : Word)
    (h : Reads d (d.regs.X19.toBitVec + BitVec.ofInt 64 off.toInt) w) :
    Kraken.Effects.run 0 (.require_exec_access p (fun _ =>
      d.load (BitVec.ofInt 64 ((d.regs.X19.toBitVec.take 64).signed + off.toInt)) .W64
        (fun v s => .done ⟨write s v, next⟩))) =
      .ok ⟨write d w, next⟩ := by
  rw [Kraken.Effects.run]
  simp only [BitVec.signed, BitVec.take, BitVec.extractLsb'_eq_self, BitVec.ofInt_add,
    BitVec.ofInt_toInt]
  rw [run_load h]
  rfl

theorem cpu_opcode (d : MachineData) (w : Word) (h : Reads d (d.regs.X19.toBitVec + 8) w) :
    cpu ⟨d, 0x404⟩ = .ok ⟨opcode d w, 0x408⟩ := by
  fetch_cpu
  exact run_ldr d _ 8 _ opcode w h

theorem cpu_operand (d : MachineData) (w : Word) (h : Reads d (d.regs.X19.toBitVec + 16) w) :
    cpu ⟨d, 0x408⟩ = .ok ⟨operand d w, 0x40c⟩ := by
  fetch_cpu
  exact run_ldr d _ 16 _ operand w h

theorem cpu_line (d : MachineData) (w : Word) (h : Reads d d.regs.X19.toBitVec w) :
    cpu ⟨d, 0x444⟩ = .ok ⟨line d w, 0x448⟩ := by
  fetch_cpu
  refine run_ldr d _ 0 _ line w ?_
  simpa only [show BitVec.ofInt 64 (0 : Int64).toInt = 0#64 from rfl, BitVec.add_zero] using h

private theorem run_beq (d : MachineData) (p : Std.Rco Int64) (yes no : Int64) :
    Kraken.Effects.run 0 (.require_exec_access p (fun _ =>
      if d.status.z then .done ⟨d, yes⟩ else .done ⟨d, no⟩)) =
      .ok ⟨d, if d.status.z then yes else no⟩ := by
  split <;> rfl

private theorem take64 (x : UInt64) : x.toBitVec.take 64 = x.toBitVec := by
  simp [BitVec.take]

theorem cpu_cmp_print (d : MachineData) :
    cpu ⟨d, 0x40c⟩ = .ok ⟨cmp d d.regs.X9.toBitVec Opcode.print.word, 0x410⟩ := by
  fetch_cpu
  rw [← take64 d.regs.X9]
  rfl

theorem cpu_beq_print (d : MachineData) :
    cpu ⟨d, 0x410⟩ = .ok ⟨d, if d.status.z then 0x428 else 0x414⟩ := by
  fetch_cpu
  exact run_beq d _ _ _

theorem cpu_cmp_goto (d : MachineData) :
    cpu ⟨d, 0x414⟩ = .ok ⟨cmp d d.regs.X9.toBitVec Opcode.goto.word, 0x418⟩ := by
  fetch_cpu
  rw [← take64 d.regs.X9]
  rfl

theorem cpu_beq_goto (d : MachineData) :
    cpu ⟨d, 0x418⟩ = .ok ⟨d, if d.status.z then 0x438 else 0x41c⟩ := by
  fetch_cpu
  exact run_beq d _ _ _

theorem cpu_cmp_end (d : MachineData) :
    cpu ⟨d, 0x41c⟩ = .ok ⟨cmp d d.regs.X9.toBitVec Opcode.endProgram.word, 0x420⟩ := by
  fetch_cpu
  rw [← take64 d.regs.X9]
  rfl

theorem cpu_beq_end (d : MachineData) :
    cpu ⟨d, 0x420⟩ = .ok ⟨d, if d.status.z then 0x460 else 0x424⟩ := by
  fetch_cpu
  exact run_beq d _ _ _

theorem cpu_bl (d : MachineData) :
    cpu ⟨d, 0x428⟩ = .ok ⟨link d, 0x45c⟩ := by
  fetch_cpu
  rfl

theorem cpu_ret (d : MachineData) :
    cpu ⟨link d, 0x45c⟩ = .ok ⟨link d, 0x42c⟩ := by
  fetch_cpu
  rfl

private theorem incr_eq (d : MachineData) :
    incr d = { d with regs.X19 := .ofBitVec (d.regs.X19.toBitVec.take 64 + 24#64) } := by
  simp [incr, BitVec.take, UInt64.ofBitVec_add]

private theorem decr_eq (d : MachineData) :
    decr d = { d with regs.X22 := .ofBitVec (d.regs.X22.toBitVec.take 64 - 1#64) } := by
  simp [decr, BitVec.take, UInt64.ofBitVec_sub]

theorem cpu_print_incr (d : MachineData) :
    cpu ⟨d, 0x42c⟩ = .ok ⟨incr d, 0x430⟩ := by
  fetch_cpu
  rw [incr_eq]
  rfl

theorem cpu_print_decr (d : MachineData) :
    cpu ⟨d, 0x430⟩ = .ok ⟨decr d, 0x434⟩ := by
  fetch_cpu
  rw [decr_eq]
  rfl

theorem cpu_back (d : MachineData) :
    cpu ⟨d, 0x434⟩ = .ok ⟨d, 0x400⟩ := by
  fetch_cpu
  rfl

private theorem mov (x : UInt64) :
    .ofBitVec (0#64 ||| (x.toBitVec.take 64 <<< (0 : Nat))) = x := by
  simp [BitVec.take]

theorem cpu_base (d : MachineData) :
    cpu ⟨d, 0x438⟩ = .ok ⟨base d, 0x43c⟩ := by
  fetch_cpu
  unfold base
  rw [← mov d.regs.X20]
  rfl

theorem cpu_count (d : MachineData) :
    cpu ⟨d, 0x43c⟩ = .ok ⟨count d, 0x440⟩ := by
  fetch_cpu
  unfold count
  rw [← mov d.regs.X21]
  rfl

theorem cpu_search (d : MachineData) :
    cpu ⟨d, 0x440⟩ = .ok ⟨d, if d.regs.X22 = 0 then 0x464 else 0x444⟩ := by
  fetch_cpu
  change Kraken.Effects.run 0 (.require_exec_access _ (fun _ =>
    if d.regs.X22.toBitVec.take 64 == 0#64 then
      .done ⟨d, _⟩ else .done ⟨d, _⟩)) = _
  have hz : d.regs.X22.toBitVec = 0#64 ↔ d.regs.X22 = 0 := UInt64.toBitVec_inj
  simp only [BitVec.take, BitVec.extractLsb'_eq_self, beq_iff_eq, hz]
  split <;> rfl

theorem cpu_cmp_line (d : MachineData) :
    cpu ⟨d, 0x448⟩ = .ok ⟨cmp d d.regs.X10.toBitVec d.regs.X0.toBitVec, 0x44c⟩ := by
  fetch_cpu
  rw [← take64 d.regs.X10,
      ← show d.regs.X0.toBitVec.take 64 <<< (0 : Nat) = d.regs.X0.toBitVec by simp [BitVec.take]]
  rfl

theorem cpu_found (d : MachineData) :
    cpu ⟨d, 0x44c⟩ = .ok ⟨d, if d.status.z then 0x404 else 0x450⟩ := by
  fetch_cpu
  exact run_beq d _ _ _

theorem cpu_search_incr (d : MachineData) :
    cpu ⟨d, 0x450⟩ = .ok ⟨incr d, 0x454⟩ := by
  fetch_cpu
  rw [incr_eq]
  rfl

theorem cpu_search_decr (d : MachineData) :
    cpu ⟨d, 0x454⟩ = .ok ⟨decr d, 0x458⟩ := by
  fetch_cpu
  rw [decr_eq]
  rfl

theorem cpu_retry (d : MachineData) :
    cpu ⟨d, 0x458⟩ = .ok ⟨d, 0x440⟩ := by
  fetch_cpu
  rfl

theorem cmp_z (d : MachineData) (x y : Word) :
    (cmp d x y).status.z = true ↔ x = y := by
  change (x - y == 0#64) = true ↔ x = y
  bv_decide

end Instr

end GWBasic.AArch64
