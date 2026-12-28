import GWBasic.Proofs.Interactive.Tape

/-! Common instruction sequences in the scanner. All copies read X1,
store one byte, and advance both pointers. A leading NUL is never
copied by the loops. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc 296 .. 356
verify_pc 360 .. 440
verify_pc 444 .. 536
verify_pc 540 .. 628
verify_pc 632 .. 648

def peeking (s : CPU.State) :=
  let p := mask (s.get .X2)
  compared ((s.put .X27 p).put .X1 (CPU.widen (s.read p))) .X1 0

def Reads (pc next : Int64) : Prop :=
  ∀ gas s, exec (gas + 4) pc s =
    exec gas (if (peeking s).equal then 4040 else next) (peeking s)

def copying (s : CPU.State) :=
  let p := mask (s.get .X3)
  (((s.put .X27 p).write p (CPU.byte (s.get .X1))).put .X2
    (s.get .X2 + 1)).put .X3 (s.get .X3 + 1)

def Copies (pc next : Int64) : Prop :=
  ∀ gas s, exec (gas + 4) pc s = exec gas next (copying s)

local macro "block4 " x:ident y:ident z:ident w:ident : tactic => `(tactic| (
  intro gas s
  rw [more ($x _), more ($y _), more ($z _), more ($w _)]
  simp [get_put, get_write, read_put, peeking, copying] <;> rfl))

theorem scan : Reads 296 312 := by block4 at296 at300 at304 at308
theorem inQuote : Reads 460 476 := by block4 at460 at464 at468 at472
theorem literalTail : Reads 504 520 := by block4 at504 at508 at512 at516
theorem dataFields : Reads 540 556 := by block4 at540 at544 at548 at552
theorem quotedData : Reads 588 604 := by block4 at588 at592 at596 at600

theorem copyByte : Copies 424 440 := by block4 at424 at428 at432 at436
theorem openQuote : Copies 444 460 := by block4 at444 at448 at452 at456
theorem copyQuote : Copies 476 492 := by block4 at476 at480 at484 at488
theorem copyTail : Copies 520 536 := by block4 at520 at524 at528 at532
theorem copyData : Copies 564 580 := by block4 at564 at568 at572 at576
theorem copyQuotedData : Copies 604 620 := by block4 at604 at608 at612 at616
theorem wordChar : Copies 636 652 := by block4 at636 at640 at644 at648

variable {w : Spec.Workspace} {n i : Nat} {xs out : List UInt8} {b : UInt8}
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
    exec (gas + 4) pc s = exec gas 4040 (peeking s) := by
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

end GWBasic.Proofs.Interactive.Entry.Scan
