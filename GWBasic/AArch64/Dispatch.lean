import GWBasic.AArch64.Blocks
import GWBasic.Interpreter.Execute

namespace GWBasic.AArch64

open Kraken.AArch64 (MachineState MachineData)
open Instr

/-- After the common step event, both interpreters make the same requests.
They finish together or resume at corresponding dispatch states. -/
inductive Matches (k : MachineState → Execution) :
    Program BasicEffect Control → Execution → Prop where
  | done (outcome : Outcome) : Matches k (pure (.done outcome)) (pure (.ok outcome))
  | next {state : BasicState} {s : MachineState} (h : Represents state s) :
      Matches k (pure (.next state)) (k s)
  | send (op : BasicEffect Unit) {x y} (h : Matches k x y) :
      Matches k (do Program.send op; x) (do Program.send op; y)

variable {p : Listing} {d : MachineData} {i : Nat} (k : MachineState → Execution)

/-- Each failed comparison consumes seven instructions and discards the
head of the unsearched suffix. The final CBZ handles a missing target. -/
private theorem search_spec (target : LineNumber) (n : Nat)
    (cur : Cursor p d i) (len : p.lines.length - i = n)
    (arg : d.regs.X0.toNat = target) :
    Matches k
      (match (p.lines.drop i).lookup target with
       | some _ => pure (.next ⟨p, target⟩)
       | none => pure (.done (.undefinedLine target)))
      (advance k (7 * n + 2) ⟨d, 0x440⟩) := by
  induction n generalizing i d with
  | zero =>
    have empty := Nat.sub_eq_zero_iff_le.mp len
    rw [List.drop_eq_nil_of_le empty, search_empty k 1 d (cur.empty_iff.mpr empty), arg]
    exact .done _
  | succ n ih =>
    have hi : i < p.lines.length := by omega
    obtain ⟨pc, stmt, entry⟩ : ∃ pc stmt, p.lines[i]? = some (pc, stmt) :=
      ⟨_, _, List.getElem?_eq_getElem hi⟩
    obtain ⟨r, dec, read, _, _⟩ := cur.fetch entry
    have more := mt cur.empty_iff.mp (Nat.not_le.mpr hi)
    have number := (Record.toLine?_spec dec).1
    have eq : r.line = d.regs.X0.toBitVec ↔ target = pc := by
      rw [← BitVec.toNat_inj, number, ← arg]
      exact eq_comm
    have at_i := (List.getElem?_eq_some_iff.mp entry).choose_spec
    rw [List.drop_eq_getElem_cons hi, at_i, List.lookup_cons,
        show 7 * (n + 1) + 2 = 7 * n + 2 + 3 + 4 by omega, search_line k _ d r.line more read]
    by_cases hit : target = pc
    · rw [ite_eq_left (eq.mpr hit), beq_iff_eq.mpr hit]
      rw [← hit] at entry
      have c : Cursor p (testLine d r.line) i := cur.preserve rfl rfl rfl rfl rfl
      exact .next (c.represents entry)
    · rw [ite_eq_right (mt eq.mp hit), beq_eq_false_iff_ne.mpr hit, search_retry]
      have c : Cursor p (decr (incr (testLine d r.line))) (i+1) :=
        cur.next hi rfl rfl rfl rfl rfl
      exact ih c (by omega) arg

private theorem goto_spec (cur : Cursor p d i) (target : LineNumber)
    (op : d.regs.X9.toBitVec = Opcode.goto.word) (arg : d.regs.X0.toNat = target) :
    Matches k
      (match p.lookup? target with
       | some _ => pure (.next ⟨p, target⟩)
       | none => pure (.done (.undefinedLine target)))
      (advance k (7 * p.lines.length + 8) ⟨d, 0x40c⟩) := by
  rw [dispatch_goto k (7 * p.lines.length + 4) d op, goto_start k (7 * p.lines.length + 2)]
  let scan := count (base (testOp (testOp d .print) .goto))
  have start : Cursor p scan 0 := by
    refine ⟨cur.table.preserve rfl rfl rfl, Nat.zero_le _, ?_, ?_⟩
    · change d.regs.X20.toNat = _
      simp [show d.regs.X20 = listingBase from cur.table.base]
    · exact cur.table.count
  exact search_spec k target p.lines.length start rfl arg

private theorem print_spec {pc : LineNumber} (cur : Cursor p d i) (value : Int)
    (entry : p.lines[i]? = some (pc, .print value))
    (op : d.regs.X9.toBitVec = Opcode.print.word) (arg : d.regs.X0.toInt64.toInt = value) :
    Matches k (do
      Program.send (.printInt value)
      match p.next? pc with
      | some next => pure (.next ⟨p, next⟩)
      | none => pure (.done .halted))
      (advance k (7 * p.lines.length + 8) ⟨d, 0x40c⟩) := by
  rw [dispatch_print k (7 * p.lines.length + 6) d op,
      print_return k (7 * p.lines.length + 1), print_entry,
      show (testOp d .print).regs.X0.toInt64.toInt = value from arg]
  apply Matches.send
  have hi := (List.getElem?_eq_some_iff.mp entry).choose
  have c : Cursor p (decr (incr (link (testOp d .print)))) (i + 1) :=
    cur.next hi rfl rfl rfl rfl rfl
  rw [Listing.next?_getElem? entry]
  cases next : p.lines[i+1]? with
  | none =>
    rw [ite_eq_left (c.empty_iff.mpr (List.getElem?_eq_none_iff.mp next))]
    exact .done _
  | some pair =>
    have more := (List.getElem?_eq_some_iff.mp next).choose
    rw [ite_eq_right (mt c.empty_iff.mp (Nat.not_le.mpr more))]
    exact .next (c.represents next)

/-- One step of the BASIC interpreter simulates the whole instruction sequence
from dispatch to the next dispatch or exit, for any continuation. -/
theorem dispatch_spec {state : BasicState} {s : MachineState} (h : Represents state s) :
    ∃ rest : Program BasicEffect Control,
      execute state = (do Program.send .step; rest) ∧
      Matches k rest (advance k (instructionBound s) s) := by
  rcases state with ⟨p, pc⟩
  rcases s with ⟨d, addr⟩
  have ha : addr = dispatchPC := h.pc
  subst addr
  obtain ⟨i, stmt, entry, pos, rem⟩ := h.cursor
  change p.lines[i]? = some (pc, stmt) at entry
  have cur : Cursor p d i :=
    ⟨h.toStores, Nat.le_of_lt (List.getElem?_eq_some_iff.mp entry).choose, pos, rem⟩
  have lookup := Listing.lookup?_eq_some_iff.mpr (List.mem_of_getElem? entry)
  obtain ⟨r, dec, _, hop, harg⟩ := cur.fetch entry
  let loaded := operand (opcode d r.opcode) r.operand
  have c : Cursor p loaded i := cur.preserve rfl rfl rfl rfl rfl
  simp only [execute, lookup, instructionBound, cur.table.count, Nat.add_comm 10]
  rw [advance_fetch k (7 * p.lines.length + 8) d r.opcode r.operand hop harg]
  have args := (Record.toLine?_spec dec).2
  cases stmt with
  | endProgram =>
    rw [dispatch_end k (7 * p.lines.length + 2) loaded args.1]
    exact ⟨_, rfl, .done .halted⟩
  | print value =>
    exact ⟨_, rfl, print_spec k c value entry args.1 args.2⟩
  | goto target =>
    exact ⟨_, rfl, goto_spec k c target args.1 args.2⟩

end GWBasic.AArch64
