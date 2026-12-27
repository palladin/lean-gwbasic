import GWBasic.Session.AArch64.Instructions

namespace GWBasic.Session.AArch64

open Kraken.AArch64 (MachineData MachineState)

variable {line : List UInt8}
variable {bytes : List UInt8} {d t : MachineData}

theorem Reader.preserve (h : Reader bytes d) (cursor : t.regs.X20 = d.regs.X20)
    (limit : t.regs.X19 = d.regs.X19) (mem : t.dmem = d.dmem) : Reader bytes t := by
  constructor
  · rw [limit, cursor]; exact h.bound
  · rw [cursor, mem]; exact h.read
  · rw [mem]; exact h.buffer

theorem Reader.empty (h : Reader bytes d) : d.regs.X20 = d.regs.X19 ↔ bytes = [] := by
  rw [← UInt64.toNat_inj, h.bound, ← List.length_eq_zero_iff]
  omega

theorem Reader.head {b : UInt8} (h : Reader (b :: bytes) d) :
    Mem.loadBytes d.dmem d.regs.X20.toBitVec 1 = some [b] := by
  have read := h.read 0 (by simp)
  rw [BitVec.add_zero] at read
  exact read

theorem Reader.advance {b : UInt8} (h : Reader (b :: bytes) d)
    (cursor : t.regs.X20 = d.regs.X20 + 1)
    (limit : t.regs.X19 = d.regs.X19) (mem : t.dmem = d.dmem) : Reader bytes t := by
  constructor
  · have size := h.bound
    rw [List.length_cons] at size
    rw [limit, cursor, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, size]
    have := d.regs.X19.toNat_lt
    omega
  · intro i hi
    have read := h.read (i + 1) (by simp [hi])
    rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i), ← BitVec.add_assoc,
      List.getElem_cons_succ] at read
    rw [mem, cursor, UInt64.toBitVec_add]
    exact read
  · rw [mem]; exact h.buffer

theorem Editor.reader (h : Editor line d) (cursor : t.regs.X20 = 0x600)
    (limit : t.regs.X19 = d.regs.X19) (mem : t.dmem = d.dmem) : Reader line t := by
  constructor
  · rw [limit, cursor]; exact h.cursor
  · intro i hi
    obtain ⟨b, read, val⟩ := h.buffer i (Nat.lt_of_lt_of_le hi h.bound)
    rw [mem, cursor]
    rw [val hi] at read
    exact read
  · rw [mem]; exact h.buffer.reset

open Instr

def firstCode : List UInt8 → UInt64
  | [] => 256
  | b :: _ => b.toUInt64

@[local simp] private theorem link_regs (d : MachineData) (a : Int64) :
    (link d a).regs.X20 = d.regs.X20 ∧ (link d a).regs.X19 = d.regs.X19 := ⟨rfl, rfl⟩

/-- At end of input the sentinel is returned without a load. Otherwise
LDRB reads the head byte and advances X20 over exactly that byte. -/
theorem next_char (h : Reader bytes d) (gas : Nat) (pc : Int64)
    (internal : PC.decode pc = .internal) :
    ∃ t, Reader bytes.tail t ∧ t.regs.X0 = firstCode bytes ∧
      advance (gas + 5) ⟨link d pc, 0x53c⟩ = advance gas ⟨t, pc⟩ := by
  let c := cmp (link d pc) d.regs.X20 d.regs.X19
  simp [decode_eq, List.lookup_cons] at internal
  cases bytes with
  | nil =>
    let t := setX0 c 256
    refine ⟨t, h.preserve rfl rfl rfl, rfl, ?_⟩
    have same := h.empty.mpr rfl
    have ret := scanReturn t pc rfl
    simp (config := {decide := true}) [advance, after, decode_eq, List.lookup_cons, scanCmp,
      atEnd, cmp_z, same, sentinel, endReturn, t, c] at ret ⊢
    rw [ret]; simp [internal]
  | cons b bs =>
    let t := setScan (setX0 c b.toUInt64) (d.regs.X20 + 1)
    refine ⟨t, h.advance rfl rfl rfl, rfl, ?_⟩
    have more := mt h.empty.mp (by simp)
    have load := readByte c b h.head
    have ret := scanReturn t pc rfl
    have ptr : (setX0 c b.toUInt64).regs.X20 = d.regs.X20 := rfl
    simp (config := {decide := true}) [advance, after, decode_eq, List.lookup_cons, scanCmp,
      atEnd, cmp_z, more, t, c] at load ret ptr ⊢
    rw [load]
    simp only [advanceScan, ptr]
    rw [ret]; simp [internal]

theorem call_next (h : Reader bytes d) (gas : Nat) {here pc : Int64}
    (call : cpu ⟨d, here⟩ = .ok ⟨link d pc, 0x53c⟩)
    (internal : PC.decode pc = .internal) :
    ∃ t, Reader bytes.tail t ∧ t.regs.X0 = firstCode bytes ∧
      advance (gas + 6) ⟨d, here⟩ = advance gas ⟨t, pc⟩ := by
  rw [advance, call, after]
  simpa (config := {decide := true}) [decode_eq, List.lookup_cons] using
    next_char h gas pc internal

theorem byte_ne_end (b : UInt8) : b.toUInt64 ≠ 256 := by
  rw [Ne, ← UInt64.toNat_inj, UInt8.toNat_toUInt64]
  exact Nat.ne_of_lt b.toNat_lt

/-- All three space loops skip zero or more spaces and consume the first
non-space byte (or read the sentinel). -/
inductive Spaces where
  | leading | mode | trailing

def Spaces.entry : Spaces → Int64
  | .leading => 0x4a8
  | .mode => 0x4f4
  | .trailing => 0x520

def Spaces.exit : Spaces → Int64
  | .leading => 0x4b4
  | .mode => 0x500
  | .trailing => 0x52c

private theorem space_step (site : Spaces) (h : Reader bytes d) (gas : Nat) :
    ∃ t, Reader bytes.tail t ∧ t.regs.X0 = firstCode bytes ∧
      advance (gas + 8) ⟨d, site.entry⟩ =
        advance gas ⟨t, if firstCode bytes = 32 then site.entry else site.exit⟩ := by
  cases site
  · obtain ⟨t, r, arg, read⟩ := call_next h (gas + 2) (leadRead d) (by rw [decode_eq]; decide)
    refine ⟨cmp t (firstCode bytes) 32, r.preserve rfl rfl rfl, arg, ?_⟩
    rw [Spaces.entry, read]
    by_cases blank : firstCode bytes = 32 <;>
      simp (config := {decide := true}) [advance, after, decode_eq, List.lookup_cons,
        leadCmp, leadSpace, arg, cmp_z, blank, Spaces.exit]
  · obtain ⟨t, r, arg, read⟩ := call_next h (gas + 2) (modeRead d) (by rw [decode_eq]; decide)
    refine ⟨cmp t (firstCode bytes) 32, r.preserve rfl rfl rfl, arg, ?_⟩
    rw [Spaces.entry, read]
    by_cases blank : firstCode bytes = 32 <;>
      simp (config := {decide := true}) [advance, after, decode_eq, List.lookup_cons,
        modeCmp, modeSpace, arg, cmp_z, blank, Spaces.exit]
  · obtain ⟨t, r, arg, read⟩ := call_next h (gas + 2) (trailRead d) (by rw [decode_eq]; decide)
    refine ⟨cmp t (firstCode bytes) 32, r.preserve rfl rfl rfl, arg, ?_⟩
    rw [Spaces.entry, read]
    by_cases blank : firstCode bytes = 32 <;>
      simp (config := {decide := true}) [advance, after, decode_eq, List.lookup_cons,
        trailCmp, trailSpace, arg, cmp_z, blank, Spaces.exit]

theorem skip_spaces (site : Spaces) (h : Reader bytes d) (gas extra : Nat)
    (fuel : 8 * bytes.length + 8 + extra ≤ gas) :
    ∃ t n, Reader (Direct.skipSpaces bytes).tail t ∧
      t.regs.X0 = firstCode (Direct.skipSpaces bytes) ∧
      8 * (Direct.skipSpaces bytes).length + extra ≤ n ∧
      advance gas ⟨d, site.entry⟩ = advance n ⟨t, site.exit⟩ := by
  induction bytes generalizing gas d with
  | nil =>
    obtain ⟨t, r, arg, step⟩ := space_step site h (gas - 8)
    rw [Nat.sub_add_cancel (by omega), ite_eq_right (by decide : firstCode [] ≠ 32)] at step
    exact ⟨t, gas - 8, r, arg, by simp [Direct.skipSpaces]; omega, step⟩
  | cons b bs ih =>
    obtain ⟨t, r, arg, step⟩ := space_step site h (gas - 8)
    rw [Nat.sub_add_cancel (by omega)] at step
    rw [List.length_cons] at fuel
    have eq : firstCode (b :: bs) = 32 ↔ b = 32 :=
      (by decide +kernel : ∀ b : UInt8, b.toUInt64 = 32 ↔ b = 32) b
    by_cases blank : b = 32
    · rw [ite_eq_left (eq.mpr blank)] at step
      simpa [Direct.skipSpaces, blank, step] using ih r (gas - 8) (by omega)
    · rw [ite_eq_right (mt eq.mp blank)] at step
      have keep : Direct.skipSpaces (b :: bs) = b :: bs := by
        simp [Direct.skipSpaces, List.dropWhile, show (b == 32) = false by simp [blank]]
      rw [keep]
      exact ⟨t, gas - 8, r, arg, by rw [List.length_cons]; omega, step⟩

end GWBasic.Session.AArch64
