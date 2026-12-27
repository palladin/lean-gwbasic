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

variable {p : Listing} {d : MachineData} {i : Nat} {env : Environment} (k : MachineState → Execution)

/-- Each failed comparison consumes seven instructions and discards the
head of the unsearched suffix. The final CBZ handles a missing target. -/
private theorem search_spec (target : LineNumber) (n : Nat)
    (cur : Cursor p d i) (len : p.lines.length - i = n)
    (memory : RepresentsEnv env d.dmem) (arg : d.regs.X0.toNat = target) :
    Matches k
      (match (p.lines.drop i).lookup target with
       | some _ => pure (.next ⟨p, target, env⟩)
       | none => pure (.done (.undefinedLine target)))
      (advance k (7 * n + 16) ⟨d, 0x440⟩) := by
  induction n generalizing i d with
  | zero =>
    have empty := Nat.sub_eq_zero_iff_le.mp len
    rw [List.drop_eq_nil_of_le empty, search_empty k 15 d (cur.empty_iff.mpr empty), arg]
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
        show 7 * (n + 1) + 16 = 7 * n + 16 + 3 + 4 by omega, search_line k _ d r.line more read]
    by_cases hit : target = pc
    · rw [ite_eq_left (eq.mpr hit), beq_iff_eq.mpr hit]
      rw [← hit] at entry
      have c : Cursor p (testLine d r.line) i := cur.preserve rfl rfl rfl rfl rfl
      exact .next (c.represents entry memory)
    · rw [ite_eq_right (mt eq.mp hit), beq_eq_false_iff_ne.mpr hit, search_retry]
      have c : Cursor p (decr (incr (testLine d r.line))) (i+1) :=
        cur.next hi rfl rfl rfl rfl rfl
      exact ih c (by omega) memory arg

private theorem goto_spec (cur : Cursor p d i) (target : LineNumber)
    (memory : RepresentsEnv env d.dmem)
    (op : d.regs.X9.toBitVec = Opcode.goto.word) (arg : d.regs.X0.toNat = target) :
    Matches k
      (match p.lookup? target with
       | some _ => pure (.next ⟨p, target, env⟩)
       | none => pure (.done (.undefinedLine target)))
      (advance k (7 * p.lines.length + 22) ⟨d, 0x40c⟩) := by
  rw [dispatch_goto k (7 * p.lines.length + 18) d op, goto_start k (7 * p.lines.length + 16)]
  let scan := count (base (testOp (testOp d .print) .goto))
  have start : Cursor p scan 0 := by
    refine ⟨cur.table.preserve rfl rfl rfl, Nat.zero_le _, ?_, ?_⟩
    · change d.regs.X20.toNat = _
      simp [show d.regs.X20 = listingBase from cur.table.base]
    · exact cur.table.count
  exact search_spec k target p.lines.length start rfl memory arg

variable {pc : LineNumber} {stmt : Statement}

/-- Both PRINT and LET increment the cursor and run the entry CBZ.
The memory supplied here is the environment *after* the statement. -/
private theorem next_spec (gas : Nat) (cur : Cursor p d i)
    (entry : p.lines[i]? = some (pc, stmt)) (memory : RepresentsEnv env d.dmem) :
    Matches k (pure (fallThrough ⟨p, pc, env⟩ env))
      (advance k (gas + 4) ⟨d, 0x42c⟩) := by
  rw [advance_next k (gas + 1), advance_entry]
  have hi := (List.getElem?_eq_some_iff.mp entry).choose
  have c : Cursor p (decr (incr d)) (i + 1) :=
    cur.next hi rfl rfl rfl rfl rfl
  simp only [fallThrough, Listing.next?_getElem? entry]
  cases next : p.lines[i+1]? with
  | none =>
    rw [ite_eq_left (c.empty_iff.mpr (List.getElem?_eq_none_iff.mp next))]
    exact .done _
  | some pair =>
    have more := (List.getElem?_eq_some_iff.mp next).choose
    rw [ite_eq_right (mt c.empty_iff.mp (Nat.not_le.mpr more))]
    exact .next (c.represents next memory)

private theorem emit_spec (gas : Nat) (cur : Cursor p d i)
    (entry : p.lines[i]? = some (pc, stmt)) (memory : RepresentsEnv env d.dmem)
    (value : Int) (arg : d.regs.X0.toInt64.toInt = value) :
    Matches k (do
      Program.send (.printInt value)
      return fallThrough ⟨p, pc, env⟩ env)
      (advance k (gas + 6) ⟨d, 0x428⟩) := by
  rw [print_return k (gas + 4), arg]
  apply Matches.send
  have c : Cursor p (link d) i := cur.preserve rfl rfl rfl rfl rfl
  exact next_spec k gas c entry memory

private theorem store_spec (gas : Nat) (cur : Cursor p d i)
    (entry : p.lines[i]? = some (pc, stmt)) (memory : RepresentsEnv env d.dmem)
    (dest : Variable) (value : Int)
    (addr : d.regs.X9.toBitVec &&& ~~~7 = slot dest) (arg : d.regs.X0.toBitVec.toInt = value) :
    Matches k (pure (fallThrough ⟨p, pc, env⟩ (env.set dest value)))
      (advance k (gas + 7) ⟨d, 0x48c⟩) := by
  obtain ⟨old, read, _⟩ := memory dest
  rw [store_variable k (gas + 4) d dest old addr read, ← arg]
  have c : Cursor p (mask d (~~~7)) i := cur.preserve rfl rfl rfl rfl rfl
  exact next_spec k gas (c.write dest d.regs.X0.toBitVec) entry (memory.write dest _)

private theorem print_spec (cur : Cursor p d i) (expr : Expr)
    (entry : p.lines[i]? = some (pc, .print expr)) (memory : RepresentsEnv env d.dmem)
    (args : Record.Fields d.regs.X9.toBitVec d.regs.X0.toBitVec (.print expr)) :
    Matches k (do
      Program.send (.printInt (expr.eval env))
      return fallThrough ⟨p, pc, env⟩ env)
      (advance k (7 * p.lines.length + 22) ⟨d, 0x40c⟩) := by
  cases expr with
  | literal value =>
    rw [dispatch_print k (7 * p.lines.length + 20) d args.1]
    have c : Cursor p (testOp d .print) i := cur.preserve rfl rfl rfl rfl rfl
    exact emit_spec k (7 * p.lines.length + 14) c entry memory value args.2
  | «variable» v =>
    obtain ⟨op, arg⟩ := args
    obtain ⟨word, read, value⟩ := memory v
    have load : Reads d d.regs.X0.toBitVec word := by rw [arg]; exact read
    rw [dispatch_extended k (7 * p.lines.length + 15) d (by rw [op]; decide)
          (by rw [op]; decide) (by rw [op]; decide),
        print_var k (7 * p.lines.length + 11) (extended d) op word load]
    have c : Cursor p (operand (testOp (extended d) .printVar) word) i :=
      cur.preserve rfl rfl rfl rfl rfl
    exact emit_spec k (7 * p.lines.length + 5) c entry memory _ value

private theorem let_tags {w : Word} (tag : w &&& 7 = 5 ∨ w &&& 7 = 6) :
    w ≠ Opcode.print.word ∧ w ≠ Opcode.goto.word ∧
    w ≠ Opcode.endProgram.word ∧ w ≠ Opcode.printVar.word := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro eq <;> subst w <;> revert tag <;> decide

private theorem assign_spec (cur : Cursor p d i) (dest : Variable) (expr : Expr)
    (entry : p.lines[i]? = some (pc, .assign dest expr)) (memory : RepresentsEnv env d.dmem)
    (args : Record.Fields d.regs.X9.toBitVec d.regs.X0.toBitVec (.assign dest expr)) :
    Matches k (pure (fallThrough ⟨p, pc, env⟩ (env.set dest (expr.eval env))))
      (advance k (7 * p.lines.length + 22) ⟨d, 0x40c⟩) := by
  cases expr with
  | literal value =>
    obtain ⟨op, arg⟩ := args
    have tag : d.regs.X9.toBitVec &&& 7 = 5 := op.symm ▸ Opcode.assign_tag dest
    obtain ⟨n1, n2, n3, n4⟩ := let_tags (.inl tag)
    rw [dispatch_extended k (7 * p.lines.length + 15) d n1 n2 n3,
        assign_literal k (7 * p.lines.length + 10) (extended d) n4 tag]
    have c : Cursor p (testAssign (extended d)) i := cur.preserve rfl rfl rfl rfl rfl
    have addr : d.regs.X9.toBitVec &&& ~~~7 = slot dest := op.symm ▸ Opcode.assign_dest dest
    exact store_spec k (7 * p.lines.length + 3) c entry memory dest value addr arg
  | «variable» v =>
    obtain ⟨op, arg⟩ := args
    obtain ⟨word, read, value⟩ := memory v
    have load : Reads d d.regs.X0.toBitVec word := by rw [arg]; exact read
    have tag : d.regs.X9.toBitVec &&& 7 = 6 := op.symm ▸ Opcode.copy_tag dest
    obtain ⟨n1, n2, n3, n4⟩ := let_tags (.inr tag)
    rw [dispatch_extended k (7 * p.lines.length + 15) d n1 n2 n3,
        assign_variable k (7 * p.lines.length + 7) (extended d) n4 tag word load]
    have c : Cursor p (operand (testCopy (extended d)) word) i :=
      cur.preserve rfl rfl rfl rfl rfl
    have addr : d.regs.X9.toBitVec &&& ~~~7 = slot dest := op.symm ▸ Opcode.copy_dest dest
    exact store_spec k (7 * p.lines.length) c entry memory dest _ addr value

/-- One step of the BASIC interpreter simulates the whole instruction sequence
from dispatch to the next dispatch or exit, for any continuation. -/
theorem dispatch_spec {state : BasicState} {s : MachineState} (h : Represents state s) :
    ∃ rest : Program BasicEffect Control,
      execute state = (do Program.send .step; rest) ∧
      Matches k rest (advance k (instructionBound s) s) := by
  rcases state with ⟨p, pc, env⟩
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
  simp only [execute, lookup, instructionBound, cur.table.count, Nat.add_comm 24]
  rw [advance_fetch k (7 * p.lines.length + 22) d r.opcode r.operand hop harg]
  have args := (Record.toLine?_spec dec).2
  cases stmt with
  | endProgram =>
    rw [dispatch_end k (7 * p.lines.length + 16) loaded args.1]
    exact ⟨_, rfl, .done .halted⟩
  | print expr =>
    exact ⟨_, rfl, print_spec k c expr entry h.environment args⟩
  | assign dest expr =>
    exact ⟨_, rfl, assign_spec k c dest expr entry h.environment args⟩
  | goto target =>
    exact ⟨_, rfl, goto_spec k c target h.environment args.1 args.2⟩

end GWBasic.AArch64
