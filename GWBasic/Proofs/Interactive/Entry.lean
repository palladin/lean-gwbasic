import GWBasic.Proofs.Interactive.Verify

/-! Enter the BASIC quotation, initialize the program pointer, and
scan the raw input buffer up to the first non-space byte or NUL. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core
open GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc L.Lsubmit
verify_pc L.submit .. L.firstChar_4
verify_pc L.accept
verify_pc L.device_accept

/-- A terminal instruction sequence, parameterized by the current EDIT capture. -/
abbrev Trace := Capture → Cycle Model.State

def segment (gas : Nat) (pc : Int64) (s : CPU.State) : Trace :=
  fun cap => advance (CPU.transition .terminal program) Model.accept Model.State.running
    (fun t => { t with pc := offset 1 }) gas cap (located pc s)

/-- Outside the listing and editing routines no capture is active. -/
def exec (gas : Nat) (pc : Int64) (s : CPU.State) := segment gas pc s none

theorem segment_none (gas : Nat) (pc : Int64) (s : CPU.State) :
    segment gas pc s none = exec gas pc s := rfl

theorem segment_exec {gas pc s left dst t} (run : segment gas pc s = segment left dst t) :
    exec gas pc s = exec left dst t :=
  congrFun run none

theorem internal {gas pc dst s t}
    (h : atInstruction pc s = .ok (.internal, located dst t)) :
    segment (gas+1) pc s = segment gas dst t := by
  funext cap
  unfold segment at *
  unfold atInstruction at h
  rw [advance]
  unfold located at *
  rw [h]

/-- Reserve the cost of the next instructions, keeping the remaining gas
as a variable. This puts the budget in the form needed by the step rules. -/
theorem splitGas (gas cost : Nat) (enough : cost ≤ gas := by omega) :
    ∃ rest, gas = rest + cost :=
  Nat.exists_eq_add_of_le' enough

variable {s t : CPU.State} {w : Spec.Workspace} {line : List UInt8} {i gas : Nat}

theorem more {pc dst : Int64}
    (h : atInstruction pc s = .ok (.internal, located dst t)) :
    exec (gas + 1) pc s = exec gas dst t :=
  segment_exec (internal h)

private theorem finish (s : CPU.State) :
    exec (gas + 1) pc%L.device_accept s =
    .pure (.next (Model.accept [] (located (CPU.returnPC s .X30) s))) := by
  have h := step%L.device_accept s
  unfold atInstruction at h
  rw [exec, segment, advance]
  unfold located at *
  rw [h]
  rfl

theorem get_put (s : CPU.State) (r q : XReg) (v : Word) :
    (s.put r v).get q = if r = q then v else s.get q := by
  simp [CPU.State.put, CPU.State.get, Std.ExtHashMap.getElem?_insert]
  split <;> simp_all

theorem transfer (h : Stored w s) (mem : t.mem = s.mem)
    (current : t.get .X9 = s.get .X9)
    (limit : t.get .X11 = .ofNat 64 (1024 + Spec.used w.lines)) : Stored w t :=
  ⟨h.capacity, current.trans h.current, Or.inr limit, h.listing.same mem, h.typed,
    fun i k => (h.values i k).same mem⟩

/-- State that survives tokenization, including the line to be edited.
65535 selects direct execution. -/
structure Context (w : Spec.Workspace) (n : Nat) (s : CPU.State) : Prop where
  stored : Stored w s
  limit : s.get .X11 = .ofNat 64 (1024 + Spec.used w.lines)
  direct : s.get .X24 = 0
  column : s.get .X13 = 0
  number : s.get .X7 = .ofNat 64 n

structure Prepared (w : Spec.Workspace) (line : List UInt8) (s : CPU.State)
    (lineNumber : Nat := 65535) : Prop extends Context w lineNumber s where
  buffer : bytesAt s 0 (line ++ [0])

/-- The reader writes the selected line number to X7. The workspace,
execution mode and output column stay unchanged. -/
theorem Context.withNumber {old n} (h : Context w old s) (mem : t.mem = s.mem)
    (keep : ∀ r ∈ [XReg.X9, .X11, .X24, .X13], t.get r = s.get r)
    (num : t.get .X7 = .ofNat 64 n) : Context w n t := by
  have limit := (keep .X11 (by decide)).trans h.limit
  exact ⟨transfer h.stored mem (keep _ (by decide)) limit, limit,
    (keep _ (by decide)).trans h.direct, (keep _ (by decide)).trans h.column, num⟩

theorem Context.keep {n} (h : Context w n s) (mem : t.mem = s.mem)
    (keep : ∀ r ∈ [XReg.X9, .X11, .X24, .X13, .X7], t.get r = s.get r) :
    Context w n t :=
  h.withNumber mem (fun r hr => keep r (List.mem_append_left [XReg.X7] hr))
    ((keep _ (by decide)).trans h.number)

theorem Prepared.keep {n} (h : Prepared w line s n) (mem : t.mem = s.mem)
    (keep : ∀ r ∈ [XReg.X9, .X11, .X24, .X13, .X7], t.get r = s.get r) :
    Prepared w line t n :=
  ⟨h.toContext.keep mem keep, h.buffer.same mem⟩

private def reset (s : CPU.State) :=
  (((s.put .X24 0).put .X13 0).put .X7 65535).put .X4 0

private theorem reset_correct (h : Stored w s) (bs : bytesAt s 0 (line ++ [0]))
    (limit : s.get .X11 = .ofNat 64 (1024 + Spec.used w.lines)) :
    Prepared w line (reset s) ∧ (reset s).get .X4 = 0 ∧
    exec (gas + 4) pc%L.resetInput s = exec gas pc%L.skipInputSpace (reset s) := by
  have endPtr : (reset s).get .X11 = .ofNat 64 (1024 + Spec.used w.lines) := by
    simp [reset, get_put, limit]
  refine ⟨⟨⟨transfer h rfl ?_ endPtr, endPtr, ?_, ?_, ?_⟩, bs⟩, ?_, ?_⟩
  all_goals try solve | simp [reset, get_put]
  · rw [more (step%L.resetInput _), more (step%L.resetInput_4 _), more (step%L.resetInput_8 _), more (step%L.resetInput_12 _)]
    rfl

private theorem enter (h : Stored w s) (bs : bytesAt s 0 (line ++ [0])) (gas : Nat) :
    ∃ t g, Prepared w line t ∧ t.get .X4 = 0 ∧ gas ≤ g ∧
      exec (gas + 8) pc%L.Lsubmit s = exec g pc%L.skipInputSpace t := by
  rw [more (step%L.Lsubmit _), more (step%L.submit _), more (step%L.submit_4 _)]
  let c := compared s .X11 0
  by_cases z : s.get .X11 = 0
  · have empty : w.lines = [] := by
      rcases h.limit with ⟨hl, _⟩ | he
      · exact hl
      rw [z, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at he
      have bound := h.capacity
      change 0 = (1024 + Spec.used w.lines) % 2^64 at he
      omega
    have ptr : (c.put .X11 1024).get .X11 = .ofNat 64 (1024 + Spec.used w.lines) := by
      rw [empty, get_put, ite_eq_left rfl]
      rfl
    have work := transfer (t := c.put .X11 1024) h rfl (by rw [get_put, ite_eq_right (by decide)]; rfl) ptr
    obtain ⟨work', cursor, run⟩ := reset_correct (line := line) (gas := gas) work bs ptr
    refine ⟨_, gas, work', cursor, Nat.le_refl _, ?_⟩
    rw [show (if !(compared s .X11 0).equal then (pc%L.resetInput : Int64) else pc%L.submit_8) = pc%L.submit_8 by
      simp [compared, z], more (step%L.submit_8 _)]
    exact run
  · have ptr : c.get .X11 = .ofNat 64 (1024 + Spec.used w.lines) :=
      h.limit.resolve_left (fun f => z f.2)
    obtain ⟨work', cursor, run⟩ := reset_correct (s := c) (line := line) (gas := gas + 1)
      (transfer h rfl rfl ptr) bs ptr
    refine ⟨_, gas + 1, work', cursor, by omega, ?_⟩
    rw [show (if !(compared s .X11 0).equal then (pc%L.resetInput : Int64) else pc%L.submit_8) = pc%L.resetInput by
      simp [compared]; exact z]
    exact run

private def inspected (s : CPU.State) (i : Nat) (b : UInt8) :=
  compared ((s.put .X27 (.ofNat 64 i)).put .X1 (CPU.widen b)) .X1 32

private theorem inspect (s : CPU.State) (i : Nat) (b : UInt8) (gas : Nat)
    (lt : i < 65536) (cursor : s.get .X4 = .ofNat 64 i)
    (read : s.read (.ofNat 64 i) = b) :
    exec (gas + 4) pc%L.skipInputSpace s = exec gas (if b = 32 then pc%L.skipInputSpace_16 else pc%L.firstChar) (inspected s i b) := by
  rw [more (step%L.skipInputSpace _), cursor, small_mask lt, more (step%L.skipInputSpace_4 _), get_put,
    ite_eq_left rfl, show (s.put .X27 (.ofNat 64 i)).read (.ofNat 64 i) = b from read,
    more (step%L.skipInputSpace_8 _), more (step%L.skipInputSpace_12 _)]
  have widen : CPU.widen b = 32 ↔ b = 32 := by
    change b.toUInt64.toBitVec = 32#64 ↔ b = 32
    rw [← BitVec.toNat_inj, ← UInt8.toNat_inj]
    simp
  simp only [inspected, compared, get_put, ite_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq, widen, ite_not]

theorem get_compared (s : CPU.State) (r q : XReg) (v : Word) :
    (compared s r v).get q = s.get q := rfl

private theorem inspected_keep (h : Prepared w line s) (i : Nat) (b : UInt8) :
    Prepared w line (inspected s i b) := by
  refine h.keep rfl ?_
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [inspected, get_compared, get_put]

private theorem cursor_kept (i : Nat) (b : UInt8) (s : CPU.State) :
    (inspected s i b).get .X4 = s.get .X4 := by
  change (((s.put .X27 (.ofNat 64 i)).put .X1 (CPU.widen b))).get .X4 = _
  simp [get_put]

private theorem next (ok : LineOK line) (h : Prepared w line s)
    (parts : line = List.replicate i 32 ++ rest) (cursor : s.get .X4 = .ofNat 64 i) (gas : Nat) :
    exec (gas + 4) pc%L.skipInputSpace s =
      exec gas (if rest.headD 0 = 32 then pc%L.skipInputSpace_16 else pc%L.firstChar) (inspected s i (rest.headD 0)) := by
  have room := ok.bound
  unfold capacity at room
  have len : i ≤ line.length := by simp [parts]
  apply inspect s i _ _ (by omega) cursor
  have read := h.buffer i (by simp; omega)
  rw [Nat.zero_add] at read
  rw [read]
  simp only [parts, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  cases rest <;> simp

private theorem skip (ok : LineOK line) (rest : List UInt8) (count : Nat)
    (h : Prepared w line s) (cursor : s.get .X4 = .ofNat 64 i)
    (parts : line = List.replicate (i + count) 32 ++ rest) (gas : Nat) :
    ∃ t, Prepared w line t ∧ t.get .X4 = .ofNat 64 (i + count) ∧
      exec (gas + count * 6) pc%L.skipInputSpace s = exec gas pc%L.skipInputSpace t := by
  induction count generalizing i s with
  | zero => exact ⟨_, h, cursor, rfl⟩
  | succ n ih =>
    have here : line = List.replicate i 32 ++ 32 :: (List.replicate n 32 ++ rest) := by
      rw [parts, ← List.replicate_append_replicate, List.replicate_succ, List.append_assoc, List.cons_append]
    let t := inspected s i 32
    let u := t.put .X4 (t.get .X4 + 1)
    have hu : Prepared w line u := by
      refine (inspected_keep h i 32).keep rfl ?_
      intro r hr
      have ne : XReg.X4 ≠ r := fun eq => by subst r; revert hr; decide
      rw [show u = t.put .X4 (t.get .X4 + 1) from rfl, get_put, ite_eq_right ne]
    have pos : u.get .X4 = .ofNat 64 (i + 1) := by
      unfold u t
      rw [get_put, ite_eq_left rfl, cursor_kept, cursor, BitVec.ofNat_add]
      rfl
    have idx : i + n.succ = i + 1 + n := by omega
    rw [idx] at parts ⊢
    obtain ⟨v, hv, pv, go⟩ := ih hu pos parts
    refine ⟨v, hv, pv, ?_⟩
    rw [show gas + n.succ * 6 = gas + n * 6 + 2 + 4 by omega, next ok h here cursor]
    change exec (gas + n * 6 + 2) pc%L.skipInputSpace_16 t = _
    rw [more (step%L.skipInputSpace_16 _), more (step%L.skipInputSpace_20 _)]
    exact go

theorem split_input (line : List UInt8) :
    ∃ (i : Nat) (rest : List UInt8), line = List.replicate i 32 ++ rest ∧ rest.headD 0 ≠ 32 := by
  induction line with
  | nil => exact ⟨0, [], rfl, by decide⟩
  | cons b bs ih =>
    by_cases h : b = 32
    · obtain ⟨i, rest, parts, first⟩ := ih
      exact ⟨i+1, rest, by rw [h, parts, List.replicate_succ, List.cons_append], first⟩
    · exact ⟨0, b :: bs, rfl, h⟩

private theorem submit_pc (s : CPU.State) (line : List UInt8) :
    (CPU.submit s line).pc = pc%L.Lsubmit := by
  suffices ∀ xs : List (UInt8 × Nat), ∀ s : CPU.State,
      (xs.foldl (fun w (b, i) => w.write (.ofNat 64 i) b) s).pc = s.pc from
    this _ {s with pc := pc%L.Lsubmit}
  intro xs
  induction xs with
  | nil => intro; rfl
  | cons x _ ih => intro s; exact ih (s.write (.ofNat 64 x.2) x.1)

private theorem dispatch (h : Prepared w line s) (cursor : s.get .X4 = .ofNat 64 i)
    (b : UInt8) (gas : Nat) :
    ∃ t, Prepared w line t ∧ t.get .X4 = .ofNat 64 i ∧ t.get .X1 = CPU.widen b ∧
      exec (gas + 2) pc%L.firstChar (inspected s i b) = exec gas (if b = 0 then pc%L.accept else pc%L.firstChar_8) t := by
  let t := inspected s i b
  have reg : t.get .X1 = CPU.widen b := by simp [t, inspected, get_compared, get_put]
  refine ⟨compared t .X1 0, (inspected_keep h i b).keep rfl (fun _ _ => rfl),
    (cursor_kept i b s).trans cursor, reg, ?_⟩
  rw [more (step%L.firstChar _), more (step%L.firstChar_4 _)]
  have widen : CPU.widen b = 0 ↔ b = 0 := by
    change b.toUInt64.toBitVec = 0#64 ↔ b = 0
    rw [← BitVec.toNat_inj, ← UInt8.toNat_inj]
    simp
  change exec gas (if (t.get .X1 == 0) then pc%L.accept else pc%L.firstChar_8) _ = _
  simp only [reg, beq_iff_eq, widen, t]

/-- Every legal line reaches the first meaningful byte in the quotation.
The cursor, input page, variables and program are related at that point.
The extra instruction on first entry initializes the program pointer. -/
theorem scan (h : Stored w s) (ok : LineOK line) {rest : List UInt8}
    (parts : line = List.replicate i 32 ++ rest) (first : rest.headD 0 ≠ 32) :
    ∃ t g, Prepared w line t ∧ t.get .X4 = .ofNat 64 i ∧ t.get .X1 = CPU.widen (rest.headD 0) ∧
      slice ≤ g + i * 6 + 14 ∧
      Model.execute none (CPU.submit s line) =
        exec g (if rest.headD 0 = 0 then pc%L.accept else pc%L.firstChar_8) t := by
  have bound := ok.bound
  unfold capacity at bound
  have room : i ≤ 255 := by simp [parts] at bound; omega
  have beginAt : Model.execute none (CPU.submit s line) =
      exec ((slice - 8) + 8) pc%L.Lsubmit (CPU.submit s line) := by
    have same : located pc%L.Lsubmit (CPU.submit s line) = CPU.submit s line := by
      unfold located
      conv => lhs; arg 1; rw [← submit_pc s line]
    rw [exec, segment, same]
    rfl
  obtain ⟨m, fuel, work, zero, enough, run⟩ :=
    enter (h.submit ok) (input_bytes line ok s) (slice - 8)
  unfold slice at enough
  obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 + 4 + i * 6 := ⟨fuel - (6 + i * 6), by omega⟩
  obtain ⟨u, hu, pos, loop⟩ :=
    skip (i := 0) ok rest i work zero (by simpa using parts) (g + 2 + 4)
  rw [Nat.zero_add] at pos
  obtain ⟨t, ready, idx, reg, go⟩ := dispatch hu pos (rest.headD 0) g
  refine ⟨t, g, ready, idx, reg, by unfold slice; omega, ?_⟩
  rw [beginAt, run, loop, next ok hu parts pos, ite_eq_right first, go]

private theorem parse_blank (i : Nat) :
    Spec.parseInput (List.replicate i 32) = .blank := by
  simp [Spec.parseInput]

theorem accept_correct {n} (h : Context w n s) (gas : Nat) :
    ∃ t, Stored w t ∧ exec (gas + 2) pc%L.accept s = .pure (.next (Model.accept [] t)) := by
  rw [more (step%L.accept _), finish]
  refine ⟨_, ?_, rfl⟩
  refine transfer h.stored rfl ?_ ?_
  · change (s.put .X30 pc%L.accept_4).get .X9 = _
    simp [get_put]
  · change (s.put .X30 pc%L.accept_4).get .X11 = _
    simp [get_put, h.limit]

/-- At every prompt, an empty submission or any number of spaces up to
the keyboard limit reopens the editor without printing another Ok. -/
theorem blank (h : Stored w s) (ok : LineOK (List.replicate i 32)) :
    Spec.Session.execute (Spec.submit { work := w } (List.replicate i 32)) =
      .pure (.next (.input ⟨.editing, []⟩ w)) ∧
    ∃ t, Stored w t ∧ Model.execute none (CPU.submit s (List.replicate i 32)) =
      .pure (.next (.input ⟨.editing, []⟩ t)) := by
  constructor
  · simp only [Spec.Session.execute, Spec.submit, Spec.step, parse_blank]
    rfl
  · obtain ⟨t, g, work, _, _, bound, run⟩ :=
      scan h ok (i := i) (rest := []) (by simp) (by decide)
    have size := ok.bound
    rw [List.length_replicate] at size
    unfold capacity at size
    unfold slice at bound
    obtain ⟨k, rfl⟩ := splitGas g 2
    rw [run]
    exact accept_correct work.toContext k

end GWBasic.Proofs.Interactive.Entry
