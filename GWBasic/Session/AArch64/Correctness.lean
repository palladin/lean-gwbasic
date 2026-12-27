import GWBasic.Session.AArch64.Dispatch

namespace GWBasic.Session.AArch64

open Kraken.AArch64 (MachineData MachineState)
open Instr

variable {line : List UInt8} {d : MachineData}

attribute [local simp] after decode_eq List.lookup_cons putReturn cmp_z

@[local simp] private theorem link_X0 (d : MachineData) (a : Int64) :
    (link d a).regs.X0 = d.regs.X0 := rfl
@[local simp] private theorem set_X0 (d : MachineData) (v : UInt64) :
    (setX0 d v).regs.X0 = v := rfl
@[local simp] private theorem cmp_regs (d : MachineData) (x y : UInt64) :
    (cmp d x y).regs = d.regs := rfl
@[local simp] private theorem ptr_X0 (d : MachineData) (v : UInt64) :
    (setPtr d v).regs.X0 = d.regs.X0 := rfl
@[local simp] private theorem store_regs (d : MachineData) : (store d).regs = d.regs := rfl

private theorem read_start (d : MachineData) :
    cycle ⟨d, 0x424⟩ = .impure .readKey fun k =>
      advance 18 ⟨link (setX0 d (keyCode k)) 0x428, 0x428⟩ := by
  simp (config := {decide := true}) [cycle, advance, readKey, readReturn]

private theorem eof_spec (d : MachineData) (line : List UInt8) :
    Matches Represents (edit line .eof)
      (advance 18 ⟨link (setX0 d (keyCode .eof)) 0x428, 0x428⟩) := by
  simp (config := {decide := true}) [edit, advance, keyCode, cmpEOF, ifEOF]
  exact .close

private theorem enter_spec (h : Editor line d) :
    Matches Represents (edit line .enter)
      (advance 18 ⟨link (setX0 d (keyCode .enter)) 0x428, 0x428⟩) := by
  simp (config := {decide := true}) [edit, output, advance, keyCode, cmpEOF, ifEOF,
    cmpEnter, ifEnter, enterCR, lf, enterLF, enterDone]
  iterate 2 (apply Matches.request; intro)
  exact .next ⟨rfl, h.bound, h.cursor, h.buffer⟩

@[local simp] private theorem link_X19 (d : MachineData) (a : Int64) :
    (link d a).regs.X19 = d.regs.X19 := rfl
@[local simp] private theorem set_X19 (d : MachineData) (v : UInt64) :
    (setX0 d v).regs.X19 = d.regs.X19 := rfl

private theorem backspace_spec (h : Editor line d) :
    Matches Represents (edit line .backspace)
      (advance 18 ⟨link (setX0 d (keyCode .backspace)) 0x428, 0x428⟩) := by
  have empty : d.regs.X19 = 0x600 ↔ line.length = 0 := by
    rw [← UInt64.toNat_inj, h.cursor]
    change 0x600 + line.length = 0x600 ↔ _
    omega
  by_cases zero : line.length = 0
  · simp (config := {decide := true}) [edit, advance, keyCode, cmpEOF, ifEOF,
      cmpEnter, ifEnter, cmpBS, ifBS, cmpEmpty, ifEmpty, empty, zero]
    exact .next ⟨rfl, h.bound, h.cursor, h.buffer⟩
  · simp (config := {decide := true}) [edit, output, advance, keyCode, cmpEOF, ifEOF,
      cmpEnter, ifEnter, cmpBS, ifBS, cmpEmpty, ifEmpty, empty, zero, dec,
      eraseBS, space, eraseSpace, bs, eraseDoneBS, eraseDone]
    iterate 3 (apply Matches.request; intro)
    refine .next ⟨rfl, ?_, ?_, h.buffer.erase⟩
    · have := h.bound; rw [List.length_dropLast]; omega
    · change (d.regs.X19 - 1).toNat = 0x600 + line.dropLast.length
      have one : (1 : UInt64).toNat = 1 := rfl
      have pos : 1 ≤ d.regs.X19 := by rw [UInt64.le_iff_toNat_le, h.cursor, one]; omega
      rw [UInt64.toNat_sub_of_le _ _ pos, h.cursor, List.length_dropLast]
      omega

/-- Only the branch with free space executes STRB. The pointed-to byte
must already be mapped, including the first character after a deletion. -/
private theorem append_spec (h : Editor line d) (byte : UInt8)
    (arg : d.regs.X0 = byte.toUInt64) (room : line.length < capacity) :
    Matches Represents (output [byte] (.pure (.next ⟨.editing, line ++ [byte]⟩)))
      (advance 10 ⟨d, 0x448⟩) := by
  obtain ⟨old, valid, _⟩ := h.buffer line.length room
  rw [← h.pointer] at valid
  simp (config := {decide := true}) [output, advance, write d old valid, inc, echoText,
    textDone, arg]
  apply Matches.request; intro
  refine .next ⟨rfl, ?_, ?_, ?_⟩
  · simpa using Nat.succ_le_of_lt room
  · change (d.regs.X19 + 1).toNat = 0x600 + (line ++ [byte]).length
    rw [UInt64.toNat_add, h.cursor, List.length_append, List.length_singleton]
    rw [show (1 : UInt64).toNat = 1 from rfl]
    unfold capacity at room
    omega
  · change Buffer _ (Mem.storeBytes d.dmem d.regs.X19.toBitVec [d.regs.X0.toUInt8])
    rw [h.pointer, arg]
    simpa using h.buffer.append room byte

private theorem text_branch (h : Editor line d) (byte : UInt8)
    (printable : 32 ≤ byte.toNat ∧ byte.toNat ≤ 126) (gas : Nat) :
    ∃ t : MachineData, Editor line t ∧ t.regs.X0 = byte.toUInt64 ∧
      advance (gas + 8) ⟨link (setX0 d (keyCode (.text byte printable))) 0x428, 0x428⟩ =
        if line.length < capacity then advance gas ⟨t, 0x448⟩ else advance gas ⟨t, 0x458⟩ := by
  have ne (v : UInt64) (lt : v.toNat < 32 ∨ 126 < v.toNat) : byte.toUInt64 ≠ v := by
    rw [Ne, ← UInt64.toNat_inj, UInt8.toNat_toUInt64]; omega
  have full : d.regs.X19 = 0x6ff ↔ ¬ line.length < capacity := by
    rw [← UInt64.toNat_inj, h.cursor]
    change 0x600 + line.length = 0x6ff ↔ _
    have := h.bound; unfold capacity at *; omega
  let x := byte.toUInt64
  let input := link (setX0 d x) 0x428
  let tested := cmp (cmp (cmp (cmp input x 256) x 13) x 8) d.regs.X19 0x6ff
  refine ⟨tested, ⟨h.bound, h.cursor, h.buffer⟩, rfl, ?_⟩
  by_cases room : line.length < capacity <;>
    simp (config := {decide := true}) [advance, keyCode, cmpEOF, ifEOF,
      cmpEnter, ifEnter, cmpBS, ifBS, ne 256 (by decide), ne 13 (by decide), ne 8 (by decide),
      cmpFull, ifFull, full, room, tested, input, x]

private theorem text_spec (h : Editor line d) (byte : UInt8)
    (printable : 32 ≤ byte.toNat ∧ byte.toNat ≤ 126) :
    Matches Represents (edit line (.text byte printable))
      (advance 18 ⟨link (setX0 d (keyCode (.text byte printable))) 0x428, 0x428⟩) := by
  obtain ⟨t, editor, arg, branch⟩ := text_branch h byte printable 10
  rw [branch, edit]
  split
  · rename_i room
    exact append_spec editor byte arg room
  · simp (config := {decide := true}) [output, advance, bell, echoBell, fullDone]
    apply Matches.request; intro
    exact .next ⟨rfl, editor.bound, editor.cursor, editor.buffer⟩

/-- The input call is a genuine branching request. No transcript is fixed. -/
theorem cycle_spec (s : State) (t : MachineState) (h : Represents s t) :
    Matches Represents (Session.cycle s) (cycle t) := by
  rcases s with ⟨phase, line⟩
  rcases t with ⟨d, pc⟩
  obtain ⟨rfl, editor⟩ := h
  cases phase with
  | startup => exact startup_spec editor
  | ready => exact ready_spec editor
  | editing =>
    change Matches Represents (.impure .readKey (edit line)) (cycle ⟨d, 0x424⟩)
    rw [read_start]
    apply Matches.request
    intro key
    cases key with
    | eof => exact eof_spec d line
    | enter => exact enter_spec editor
    | backspace => exact backspace_spec editor
    | text byte printable => exact text_spec editor byte printable

theorem session_correct {s : State} {t : MachineState} (h : Represents s t) :
    Agree (session s).run (runKraken t).run := by
  apply agree_iff_prefixes.mpr
  intro n
  exact ⟨n, n, fun f g hfg =>
    (loop_correspond cycle_spec h f g).prefixes n hfg.1 hfg.2⟩

theorem boot_correct : Agree (session boot).run (runKraken initial).run :=
  session_correct initial_represents

theorem runKraken_eq (fuel : Nat) :
    (runKraken initial).run fuel = (session boot).run fuel :=
  ((loop_correspond cycle_spec initial_represents fuel fuel).same rfl).symm

end GWBasic.Session.AArch64
