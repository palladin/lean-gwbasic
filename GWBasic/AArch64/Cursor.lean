import GWBasic.AArch64.Invariant

namespace GWBasic.AArch64

open Kraken.AArch64 (MachineState MachineData)

/-- The value returned by a successful 64-bit LDR. -/
def Reads (d : MachineData) (addr value : Word) : Prop :=
  (Mem.loadBytes d.dmem addr 8).map (BitVec.ofBytes 64) = some value

private theorem load_length {m : Mem 64} {addr : Word} {n : Nat} {bs : List UInt8}
    (h : Mem.loadBytes m addr n = some bs) : bs.length = n := by
  have aux {xs : List (Option UInt8)} {ys : List UInt8}
      (hy : xs.mapM id = some ys) : ys.length = xs.length := by
    induction xs generalizing ys with
    | nil => rw [List.mapM_nil] at hy; cases hy; rfl
    | cons x xs ih =>
      rw [List.mapM_cons] at hy
      cases x <;> cases ht : xs.mapM id <;> simp [ht] at hy
      subst ys
      simp [ih ht]
  simpa using aux h

private theorem load_add (m : Mem 64) (addr : Word) (a b : Nat) :
    Mem.loadBytes m addr (a + b) = (do
      let xs ← Mem.loadBytes m addr a
      let ys ← Mem.loadBytes m (addr + BitVec.ofNat 64 a) b
      return xs ++ ys) := by
  unfold Mem.loadBytes
  rw [List.range_add, List.map_append, List.map_map, List.mapM_append]
  simp only [Function.comp_def, BitVec.ofNat_add, BitVec.add_assoc]

private theorem read_words {d : MachineData} {addr : Word} {r : Record}
    (h : (Mem.loadBytes d.dmem addr Record.byteSize).bind Record.read? = some r) :
    Reads d addr r.line ∧ Reads d (addr + 8) r.opcode ∧ Reads d (addr + 16) r.operand := by
  rw [show Record.byteSize = 8 + (8 + 8) from rfl, load_add, load_add,
      BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = 16 from rfl] at h
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, ⟨xs, hx, _, ⟨ys, hy, zs, hz, rfl⟩, rfl⟩, hr⟩ := h
  rw [Record.read?_words (load_length hx) (load_length hy) (load_length hz)] at hr
  cases hr
  unfold Reads
  erw [hx, hy, hz]
  exact ⟨rfl, rfl, rfl⟩

/-- The scan may also point one record past the table, with zero remaining. -/
structure Cursor (p : Listing) (d : MachineData) (i : Nat) : Prop where
  table : Stores p ⟨d, dispatchPC⟩
  bound : i ≤ p.lines.length
  address : d.regs.X19.toNat = listingBase.toNat + i * Record.byteSize
  remaining : d.regs.X22.toNat = p.lines.length - i

variable {p : Listing} {d d' : MachineData} {i : Nat}

theorem Stores.preserve (h : Stores p ⟨d, dispatchPC⟩)
    (base : d'.regs.X20 = d.regs.X20) (count : d'.regs.X21 = d.regs.X21)
    (mem : d'.dmem = d.dmem) : Stores p ⟨d', dispatchPC⟩ := by
  refine ⟨base.trans h.base, (congrArg UInt64.toNat count).trans h.count, h.fits, ?_⟩
  intro j
  simp only [← h.fetch, readLine?, base, count, mem]

theorem Cursor.preserve (h : Cursor p d i)
    (base : d'.regs.X20 = d.regs.X20) (count : d'.regs.X21 = d.regs.X21)
    (mem : d'.dmem = d.dmem) (addr : d'.regs.X19 = d.regs.X19)
    (rem : d'.regs.X22 = d.regs.X22) : Cursor p d' i :=
  ⟨h.table.preserve base count mem, h.bound, addr ▸ h.address, rem ▸ h.remaining⟩

theorem Cursor.next (h : Cursor p d i) (hi : i < p.lines.length)
    (base : d'.regs.X20 = d.regs.X20) (count : d'.regs.X21 = d.regs.X21)
    (mem : d'.dmem = d.dmem) (addr : d'.regs.X19 = d.regs.X19 + 24)
    (rem : d'.regs.X22 = d.regs.X22 - 1) : Cursor p d' (i+1) := by
  refine ⟨h.table.preserve base count mem, hi, ?_, ?_⟩
  · have fits := h.table.fits
    rw [addr, UInt64.toNat_add, h.address, show (24 : UInt64).toNat = 24 from rfl, Nat.mod_eq_of_lt]
    all_goals unfold Record.byteSize at *; omega
  · have one : (1 : UInt64).toNat = 1 := rfl
    rw [rem, UInt64.toNat_sub_of_le, h.remaining]
    · omega
    · rw [UInt64.le_iff_toNat_le, h.remaining]
      omega

theorem Cursor.empty_iff (h : Cursor p d i) :
    d.regs.X22 = 0 ↔ p.lines.length ≤ i := by
  rw [← UInt64.toNat_inj, h.remaining]
  exact Nat.sub_eq_zero_iff_le

theorem Cursor.represents {pc : LineNumber} {stmt : Statement}
    (h : Cursor p d i) (line : p.lines[i]? = some (pc, stmt)) :
    Represents ⟨p, pc⟩ ⟨d, dispatchPC⟩ :=
  ⟨h.table, rfl, i, stmt, line, h.address, h.remaining⟩

theorem Cursor.fetch {entry : Line} (h : Cursor p d i) (line : p.lines[i]? = some entry) :
    ∃ r : Record, r.toLine? = some entry ∧
      Reads d d.regs.X19.toBitVec r.line ∧
      Reads d (d.regs.X19.toBitVec + 8) r.opcode ∧
      Reads d (d.regs.X19.toBitVec + 16) r.operand := by
  have inside := (List.getElem?_eq_some_iff.mp line).choose
  have address : d.regs.X19.toBitVec =
      d.regs.X20.toBitVec + BitVec.ofNat 64 (i * Record.byteSize) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
    change d.regs.X19.toNat = (d.regs.X20.toNat + _) % _
    rw [show d.regs.X20 = listingBase from h.table.base, ← h.address, Nat.mod_eq_of_lt]
    exact d.regs.X19.toNat_lt
  have read := (h.table.fetch i).trans line
  simp only [readLine?, h.table.count, inside, ite_true, ← address] at read
  obtain ⟨r, hr, dec⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨r, dec, read_words hr⟩

end GWBasic.AArch64
