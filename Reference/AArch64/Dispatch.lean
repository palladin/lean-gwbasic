import Reference.AArch64.Blocks
import Reference.Interpreter.Execute

namespace GWBasic.Reference.AArch64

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
    (cur : Cursor p d i) (len : p.statements.length - i = n)
    (memory : RepresentsEnv env d.dmem) (arg : d.regs.X0.toNat = target) :
    Matches k
      (match (p.statements.drop i).findIdx? (fun entry => target == entry.1) with
       | some offset => pure (.next ⟨p, i + offset, env⟩)
       | none => pure (.done (.undefinedLine target d.regs.X12.toNat)))
      (advance k (7 * n + 16) ⟨d, 0x440⟩) := by
  induction n generalizing i d with
  | zero =>
    have empty := Nat.sub_eq_zero_iff_le.mp len
    rw [List.drop_eq_nil_of_le empty, search_empty k 15 d (cur.empty_iff.mpr empty), arg]
    exact .done _
  | succ n ih =>
    have hi : i < p.statements.length := by omega
    obtain ⟨pc, stmt, entry⟩ : ∃ pc stmt, p.statements[i]? = some (pc, stmt) :=
      ⟨_, _, List.getElem?_eq_getElem hi⟩
    obtain ⟨r, dec, read, _, _⟩ := cur.fetch entry
    have more := mt cur.empty_iff.mp (Nat.not_le.mpr hi)
    have number := (Record.toLine?_spec dec).1
    have eq : r.line = d.regs.X0.toBitVec ↔ target = pc := by
      rw [← BitVec.toNat_inj, number, ← arg]
      exact eq_comm
    have at_i := (List.getElem?_eq_some_iff.mp entry).choose_spec
    rw [List.drop_eq_getElem_cons hi, at_i, List.findIdx?_cons,
        show 7 * (n + 1) + 16 = 7 * n + 16 + 3 + 4 by omega, search_line k _ d r.line more read]
    dsimp only
    by_cases hit : target = pc
    · rw [ite_eq_left (eq.mpr hit), beq_iff_eq.mpr hit]
      simp only [ite_true, Nat.add_zero]
      have c : Cursor p (testLine d r.line) i := cur.preserve rfl rfl rfl rfl rfl
      exact .next (c.represents entry memory)
    · rw [ite_eq_right (mt eq.mp hit), beq_eq_false_iff_ne.mpr hit, search_retry]
      have c : Cursor p (decr (incr (testLine d r.line))) (i+1) :=
        cur.next hi rfl rfl rfl rfl rfl
      have rest := ih c (by omega) memory arg
      cases r : (p.statements.drop (i+1)).findIdx? (fun entry => target == entry.1) <;>
        simp [r, Nat.succ_add] at rest ⊢ <;> exact rest

private theorem goto_spec (cur : Cursor p d i) (target src : LineNumber)
    (source : d.regs.X12.toNat = src)
    (memory : RepresentsEnv env d.dmem)
    (op : d.regs.X9.toBitVec = Opcode.goto.word) (arg : d.regs.X0.toNat = target) :
    Matches k
      (match p.findLine? target with
       | some index => pure (.next ⟨p, index, env⟩)
       | none => pure (.done (.undefinedLine target src)))
      (advance k (7 * p.statements.length + 22) ⟨d, 0x40c⟩) := by
  rw [dispatch_goto k (7 * p.statements.length + 18) d op, goto_start k (7 * p.statements.length + 16)]
  let scan := count (base (testOp (testOp d .print) .goto))
  have start : Cursor p scan 0 := by
    refine ⟨cur.table.preserve rfl rfl rfl, Nat.zero_le _, ?_, ?_⟩
    · change d.regs.X20.toNat = _
      simp [show d.regs.X20 = listingBase from cur.table.base]
    · exact cur.table.count
  have origin : scan.regs.X12.toNat = src := source
  simpa [Listing.findLine?, origin] using search_spec k target p.statements.length start rfl memory arg

variable {pc : LineNumber} {stmt : Statement}

/-- Both PRINT and LET increment the cursor and run the entry CBZ.
The memory supplied here is the environment *after* the statement. -/
private theorem next_spec (gas : Nat) (cur : Cursor p d i)
    (entry : p.statements[i]? = some (pc, stmt)) (memory : RepresentsEnv env d.dmem) :
    Matches k (pure (fallThrough ⟨p, i, env⟩ env))
      (advance k (gas + 4) ⟨d, 0x42c⟩) := by
  rw [advance_next k (gas + 1), advance_entry]
  have hi := (List.getElem?_eq_some_iff.mp entry).choose
  have c : Cursor p (decr (incr d)) (i + 1) :=
    cur.next hi rfl rfl rfl rfl rfl
  unfold fallThrough
  cases next : p.statements[i+1]? with
  | none =>
    rw [ite_eq_left (c.empty_iff.mpr (List.getElem?_eq_none_iff.mp next))]
    exact .done _
  | some pair =>
    have more := (List.getElem?_eq_some_iff.mp next).choose
    rw [ite_eq_right (mt c.empty_iff.mp (Nat.not_le.mpr more))]
    exact .next (c.represents next memory)

private theorem emit_spec (gas : Nat) (cur : Cursor p d i)
    (entry : p.statements[i]? = some (pc, stmt)) (memory : RepresentsEnv env d.dmem)
    (value : Int) (arg : d.regs.X0.toInt64.toInt = value) :
    Matches k (do
      Program.send (.printInt value)
      return fallThrough ⟨p, i, env⟩ env)
      (advance k (gas + 6) ⟨d, 0x428⟩) := by
  rw [print_return k (gas + 4), arg]
  apply Matches.send
  have c : Cursor p (link d) i := cur.preserve rfl rfl rfl rfl rfl
  exact next_spec k gas c entry memory

private theorem store_spec (gas : Nat) (cur : Cursor p d i)
    (entry : p.statements[i]? = some (pc, stmt)) (memory : RepresentsEnv env d.dmem)
    (dest : Variable) (value : Int)
    (addr : d.regs.X9.toBitVec &&& ~~~7 = slot dest) (arg : d.regs.X0.toBitVec.toInt = value) :
    Matches k (pure (fallThrough ⟨p, i, env⟩ (env.set dest value)))
      (advance k (gas + 7) ⟨d, 0x48c⟩) := by
  obtain ⟨old, read, _⟩ := memory dest
  rw [store_variable k (gas + 4) d dest old addr read, ← arg]
  have c : Cursor p (mask d (~~~7)) i := cur.preserve rfl rfl rfl rfl rfl
  exact next_spec k gas (c.write dest d.regs.X0.toBitVec) entry (memory.write dest _)

private theorem print_spec (cur : Cursor p d i) (expr : Expr)
    (entry : p.statements[i]? = some (pc, .print expr)) (memory : RepresentsEnv env d.dmem)
    (args : Record.Fields d.regs.X9.toBitVec d.regs.X0.toBitVec (.print expr)) :
    Matches k (do
      Program.send (.printInt (expr.eval env))
      return fallThrough ⟨p, i, env⟩ env)
      (advance k (7 * p.statements.length + 22) ⟨d, 0x40c⟩) := by
  cases expr with
  | literal value =>
    rw [dispatch_print k (7 * p.statements.length + 20) d args.1]
    have c : Cursor p (testOp d .print) i := cur.preserve rfl rfl rfl rfl rfl
    exact emit_spec k (7 * p.statements.length + 14) c entry memory value args.2
  | «variable» v =>
    obtain ⟨op, arg⟩ := args
    obtain ⟨word, read, value⟩ := memory v
    have load : Reads d d.regs.X0.toBitVec word := by rw [arg]; exact read
    rw [dispatch_extended k (7 * p.statements.length + 15) d (by rw [op]; decide)
          (by rw [op]; decide) (by rw [op]; decide),
        print_var k (7 * p.statements.length + 11) (extended d) op word load]
    have c : Cursor p (operand (testOp (extended d) .printVar) word) i :=
      cur.preserve rfl rfl rfl rfl rfl
    exact emit_spec k (7 * p.statements.length + 5) c entry memory _ value

private theorem let_tags {w : Word} (tag : w &&& 7 = 5 ∨ w &&& 7 = 6) :
    w ≠ Opcode.print.word ∧ w ≠ Opcode.goto.word ∧
    w ≠ Opcode.endProgram.word ∧ w ≠ Opcode.printVar.word := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro eq <;> subst w <;> revert tag <;> decide

private theorem assign_spec (cur : Cursor p d i) (dest : Variable) (expr : Expr)
    (entry : p.statements[i]? = some (pc, .assign dest expr)) (memory : RepresentsEnv env d.dmem)
    (args : Record.Fields d.regs.X9.toBitVec d.regs.X0.toBitVec (.assign dest expr)) :
    Matches k (pure (fallThrough ⟨p, i, env⟩ (env.set dest (expr.eval env))))
      (advance k (7 * p.statements.length + 22) ⟨d, 0x40c⟩) := by
  cases expr with
  | literal value =>
    obtain ⟨op, arg⟩ := args
    have tag : d.regs.X9.toBitVec &&& 7 = 5 := op.symm ▸ Opcode.assign_tag dest
    obtain ⟨n1, n2, n3, n4⟩ := let_tags (.inl tag)
    rw [dispatch_extended k (7 * p.statements.length + 15) d n1 n2 n3,
        assign_literal k (7 * p.statements.length + 10) (extended d) n4 tag]
    have c : Cursor p (testAssign (extended d)) i := cur.preserve rfl rfl rfl rfl rfl
    have addr : d.regs.X9.toBitVec &&& ~~~7 = slot dest := op.symm ▸ Opcode.assign_dest dest
    exact store_spec k (7 * p.statements.length + 3) c entry memory dest value addr arg
  | «variable» v =>
    obtain ⟨op, arg⟩ := args
    obtain ⟨word, read, value⟩ := memory v
    have load : Reads d d.regs.X0.toBitVec word := by rw [arg]; exact read
    have tag : d.regs.X9.toBitVec &&& 7 = 6 := op.symm ▸ Opcode.copy_tag dest
    obtain ⟨n1, n2, n3, n4⟩ := let_tags (.inr tag)
    rw [dispatch_extended k (7 * p.statements.length + 15) d n1 n2 n3,
        assign_variable k (7 * p.statements.length + 7) (extended d) n4 tag word load]
    have c : Cursor p (operand (testCopy (extended d)) word) i :=
      cur.preserve rfl rfl rfl rfl rfl
    have addr : d.regs.X9.toBitVec &&& ~~~7 = slot dest := op.symm ▸ Opcode.copy_dest dest
    exact store_spec k (7 * p.statements.length) c entry memory dest _ addr value

/-- One step of the BASIC interpreter simulates the whole instruction sequence
from dispatch to the next dispatch or exit, for any continuation. -/
theorem dispatch_spec {state : BasicState} {s : MachineState} (h : Represents state s) :
    ∃ rest : Program BasicEffect Control,
      execute state = (do Program.send .step; rest) ∧
      Matches k rest (advance k (instructionBound s) s) := by
  rcases state with ⟨p, i, env⟩
  rcases s with ⟨d, addr⟩
  have ha : addr = dispatchPC := h.pc
  subst addr
  obtain ⟨pc, stmt, entry, pos, rem⟩ := h.cursor
  change p.statements[i]? = some (pc, stmt) at entry
  have cur : Cursor p d i :=
    ⟨h.toStores, Nat.le_of_lt (List.getElem?_eq_some_iff.mp entry).choose, pos, rem⟩
  obtain ⟨r, dec, hline, hop, harg⟩ := cur.fetch entry
  let loaded := operand (header d r.line r.opcode) r.operand
  have c : Cursor p loaded i := cur.preserve rfl rfl rfl rfl rfl
  simp only [execute, entry, instructionBound, cur.table.count, Nat.add_comm 24]
  rw [advance_fetch k (7 * p.statements.length + 22) d r.line r.opcode r.operand hline hop harg]
  have source : loaded.regs.X12.toNat = pc := (Record.toLine?_spec dec).1
  have args := (Record.toLine?_spec dec).2
  cases stmt with
  | endProgram =>
    rw [dispatch_end k (7 * p.statements.length + 16) loaded args.1]
    exact ⟨_, rfl, .done .halted⟩
  | print expr =>
    exact ⟨_, rfl, print_spec k c expr entry h.environment args⟩
  | assign dest expr =>
    exact ⟨_, rfl, assign_spec k c dest expr entry h.environment args⟩
  | goto target =>
    exact ⟨_, rfl, goto_spec k c target pc source h.environment args.1 args.2⟩
  | skip =>
    have op : loaded.regs.X9.toBitVec = Opcode.skip.word := args.1
    rw [dispatch_extended k (7 * p.statements.length + 15) loaded
          (by rw [op]; decide) (by rw [op]; decide) (by rw [op]; decide),
        skip_statement k (7 * p.statements.length + 6) (extended loaded) op]
    have skipped : Cursor p (testSkip (extended loaded)) i := c.preserve rfl rfl rfl rfl rfl
    exact ⟨_, rfl, next_spec k (7 * p.statements.length + 2) skipped entry h.environment⟩
  | invalid err =>
    have op : loaded.regs.X9.toBitVec = Opcode.invalid.word := args.1
    rw [dispatch_extended k (7 * p.statements.length + 15) loaded
          (by rw [op]; decide) (by rw [op]; decide) (by rw [op]; decide),
        invalid_statement k (7 * p.statements.length + 4) (extended loaded) op err args.2,
        show (extended loaded).regs.X12.toNat = pc from source]
    exact ⟨_, rfl, .done _⟩

end GWBasic.Reference.AArch64
