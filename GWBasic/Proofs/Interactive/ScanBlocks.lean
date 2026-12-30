import GWBasic.Proofs.Text.ScanRegion

/-! Common instruction sequences in the scanner. All copies read X1,
store one byte, and advance both pointers. A leading NUL is never
copied by the loops. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

local macro "block4 " x:term:max y:term:max z:term:max w:term:max : tactic => do
  let advance := Lean.mkIdent `more
  let peek := Lean.mkIdent `peeking
  let copy := Lean.mkIdent `copying
  `(tactic| (
    intro gas s
    rw [$advance ($x _), $advance ($y _), $advance ($z _), $advance ($w _)]
    simp [get_put, get_write, read_put, $peek:ident, $copy:ident] <;> rfl))

both_images
verify_pc L.scan .. L.scan_60
verify_pc L.foldCase .. L.copyByte_16
verify_pc L.quoted .. L.literalTail_32
verify_pc L.dataFields .. L.quotedData_40
verify_pc L.word .. L.wordChar_12

def peeking (s : CPU.State) :=
  let p := mask (s.get .X2)
  compared ((s.put .X27 p).put .X1 (CPU.widen (s.read p))) .X1 0

def Reads (pc next : Int64) : Prop :=
  ∀ gas s, exec (gas + 4) pc s =
    exec gas (if (peeking s).equal then pc%L.scanned else next) (peeking s)

def copying (s : CPU.State) :=
  let p := mask (s.get .X3)
  (((s.put .X27 p).write p (CPU.byte (s.get .X1))).put .X2
    (s.get .X2 + 1)).put .X3 (s.get .X3 + 1)

def Copies (pc next : Int64) : Prop :=
  ∀ gas s, exec (gas + 4) pc s = exec gas next (copying s)

theorem scan : Reads pc%L.scan pc%L.scan_16 := by block4 step%L.scan step%L.scan_4 step%L.scan_8 step%L.scan_12
theorem inQuote : Reads pc%L.inQuote pc%L.inQuote_16 := by block4 step%L.inQuote step%L.inQuote_4 step%L.inQuote_8 step%L.inQuote_12
theorem literalTail : Reads pc%L.literalTail pc%L.literalTail_16 := by block4 step%L.literalTail step%L.literalTail_4 step%L.literalTail_8 step%L.literalTail_12
theorem dataFields : Reads pc%L.dataFields pc%L.dataFields_16 := by block4 step%L.dataFields step%L.dataFields_4 step%L.dataFields_8 step%L.dataFields_12
theorem quotedData : Reads pc%L.quotedData pc%L.quotedData_16 := by block4 step%L.quotedData step%L.quotedData_4 step%L.quotedData_8 step%L.quotedData_12

theorem copyByte : Copies pc%L.copyByte pc%L.copyByte_16 := by block4 step%L.copyByte step%L.copyByte_4 step%L.copyByte_8 step%L.copyByte_12
theorem openQuote : Copies pc%L.quoted pc%L.inQuote := by block4 step%L.quoted step%L.quoted_4 step%L.quoted_8 step%L.quoted_12
theorem copyQuote : Copies pc%L.inQuote_16 pc%L.inQuote_32 := by block4 step%L.inQuote_16 step%L.inQuote_20 step%L.inQuote_24 step%L.inQuote_28
theorem copyTail : Copies pc%L.literalTail_16 pc%L.literalTail_32 := by block4 step%L.literalTail_16 step%L.literalTail_20 step%L.literalTail_24 step%L.literalTail_28
theorem copyData : Copies pc%L.dataFields_24 pc%L.dataFields_40 := by block4 step%L.dataFields_24 step%L.dataFields_28 step%L.dataFields_32 step%L.dataFields_36
theorem copyQuotedData : Copies pc%L.quotedData_16 pc%L.quotedData_32 := by block4 step%L.quotedData_16 step%L.quotedData_20 step%L.quotedData_24 step%L.quotedData_28
theorem wordChar : Copies pc%L.wordChar pc%L.wordChar_16 := by block4 step%L.wordChar step%L.wordChar_4 step%L.wordChar_8 step%L.wordChar_12

variable {w : Environment} {n i : Nat} {xs out : List UInt8} {b : UInt8}
  {target : Bool} {s : CPU.State} {pc next : Int64}

theorem peek (h : Tape w n i xs out target s) :
    Tape w n i xs out target (peeking s) ∧ (peeking s).get .X1 = CPU.widen (xs.headD 0) := by
  refine ⟨((h.put .X27 _).put .X1 _).cmp .X1 _, ?_⟩
  simp [peeking, get_compared, get_put, h.source, h.here.1, h.here.2]

theorem Reads.nextByte (block : Reads pc next) (h : Tape w n i (b :: xs) out target s)
    (gas : Nat) :
    exec (gas + 4) pc s = exec gas next (peeking s) := by
  have nz : CPU.widen b ≠ 0 := by
    have := (h.legal.printable b List.mem_cons_self).1
    rw [Ne, ← BitVec.toNat_inj, Reader.wide]
    change b.toNat ≠ 0
    omega
  have off : ¬(peeking s).equal = true := by
    change ¬((peeking s).get .X1 == 0) = true
    rw [(peek h).2, beq_iff_eq]
    exact nz
  rw [block, ite_eq_right off]

theorem Reads.endOfText (block : Reads pc next) (h : Tape w n i [] out target s)
    (gas : Nat) :
    exec (gas + 4) pc s = exec gas pc%L.scanned (peeking s) := by
  have on_ : (peeking s).equal = true := by
    change ((peeking s).get .X1 == 0) = true
    rw [(peek h).2]
    rfl
  rw [block, ite_eq_left on_]

theorem Copies.push (block : Copies pc next) (h : Tape w n i (b :: xs) out target s)
    {v : UInt8} (val : s.get .X1 = CPU.widen v) (gas : Nat) :
    exec (gas + 4) pc s = exec gas next (Scan.push s i out v) := by
  rw [block, copying, h.dest, small_mask h.room, val, byte_widen, h.source]
  unfold Scan.push
  rw [BitVec.ofNat_add (x := i), BitVec.ofNat_add (x := 61440 + out.length)]
  rfl

theorem push_reg (s : CPU.State) (i : Nat) (out : List UInt8) (v : UInt8) (r : XReg)
    (free : r ≠ .X2 ∧ r ≠ .X3 ∧ r ≠ .X27 := by decide) :
    (push s i out v).get r = s.get r := by
  simp [push, get_put, get_write, Ne.symm free.1, Ne.symm free.2.1, Ne.symm free.2.2]

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
