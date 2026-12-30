import GWBasic.Proofs.Interactive.Control.FrameMemory
import GWBasic.Proofs.Interactive.Input.Region

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code)
open Stack

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {stop : Nat} {xs : Code}

verify_pc L.inputCmd .. L.inputCmd_8

variable {i row : Nat} {bs : List UInt8} {rs : List XReg}

/-- INPUT uses the block from 888 through 897. Its stores leave all
scalars, active stack frames, and text untouched. -/
theorem retain (w : Writes m t i bs rs) (low : 888 ≤ i) (high : i+bs.length ≤ 898)
    (d : Nat) (fits : d ≤ Spec.frameLimit) : Retains d m t := by
  intro j data buf window
  unfold base at window
  unfold Spec.frameLimit at fits
  exact w.preserve (by omega) buf (by omega) (by omega)

theorem preserved (h : Status s p stop m) (w : Writes m t i bs rs)
    (low : 888 ≤ i) (high : i+bs.length ≤ 898)
    (reg : ∀ q ∈ [XReg.X9,.X11,.X13,.X24], t.get q = m.get q)
    (origin : p.line ≠ none → t.get .X10 = m.get .X10 ∧ t.get .X12 = m.get .X12) :
    Status s p stop t := by
  have keep : Retains s.stack.length m t := retain w low high _ h.active.frames.fits
  have frames : Represents s.work.lines s.stack t :=
    h.active.frames.preserve fun buf window => w.preserve (by omega) buf (by omega) (by omega)
  exact keep.status h frames reg origin

theorem save (h : Status s p stop m) (cur : Cursor stop (.keyword .input :: xs) m)
    (gas : Nat) :
    ∃ g t row, gas ≤ g ∧ exec (gas+29) pc%L.inputCmd m = exec g pc%L.inputCmd_8 t ∧
      Status s p stop t ∧ Cursor stop (.keyword .input :: xs) t ∧
      Origin s.work.lines stop p.line p.following row ∧
      bytesAt t 890 (savedBytes (address stop (.keyword .input :: xs)) row (p.line.getD 0)) := by
  let a := (m.put .X8 888).put .X30 pc%L.inputCmd_8
  have fr : Frame m a [.X8,.X30] := by unfold a; keep_registers
  have ctx := h.keep fr
  have atCmd := cur.keep fr
  obtain ⟨row,origin,record,sr,sl,noLine⟩ := originInfo ctx
  obtain ⟨g,t,left,run,w,held⟩ := saveCursor (p := p) (i := 888) (by simp [a,get_put]) (by decide)
    atCmd.ptr atCmd.toBuffer.fits ctx.active.direct record (fun l eq => (ctx.active.location l eq).2)
    sr sl noLine gas
  rw [show CPU.returnPC a .X30 = pc%L.inputCmd_8 by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]; rfl] at run
  have high : 888+2+(savedBytes (address stop (.keyword .input :: xs)) row (p.line.getD 0)).length ≤ 898 :=
    by change 890+6 ≤ 898; decide
  have keep : Retains s.stack.length a t := retain w (by decide) high _ ctx.active.frames.fits
  execute_pc L.inputCmd .. L.inputCmd_4
  refine ⟨g,t,row,left,run,preserved ctx w (by decide) high ?_ held,
    ⟨keep.buffer atCmd.toBuffer,(w.reg _ (by decide)).trans atCmd.ptr,
      (w.reg _ (by decide)).trans atCmd.val⟩,origin,w.bytes (by omega)⟩
  intro q hq
  apply w.reg
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide

abbrev storeRegs : List XReg := [.X0,.X20,.X27]

both_images

verify_pc L.inputTargets .. L.inputTargets_28

theorem storePointer (ptr : m.get .X4 = .ofNat 64 i) (fit : i < 65536) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.inputTargets m = exec gas pc%L.checkTarget t ∧
      Writes m t 896 (word i) storeRegs := by
  input_pc L.inputTargets .. L.inputTargets_28
  simp only [get_put,ite_true,reduceCtorEq,ite_false,get_write,ptr,show mask 896 = 896 from rfl,
    show mask 897 = 897 from rfl,Store.lowByte (by omega : i < 2^64),
    show (256 : Word) = 256#64 from rfl,Store.highByte (by omega : i < 2^64),
    Nat.shiftRight_eq_div_pow]
  refine ⟨_,rfl,?_⟩
  apply Writes.join (t := ((m.put .X0 896).put .X27 896).write 896 i.toUInt8) (bs := [i.toUInt8])
  · apply Writes.before (Writes.byte _)
    keep_registers
  · apply Writes.before (Writes.byte _)
    keep_registers

end_images

theorem storeTargets (cur : Cursor stop xs m) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.inputTargets m = exec gas pc%L.checkTarget t ∧
      Writes m t 896 (word (address stop xs)) storeRegs :=
  storePointer cur.ptr cur.toBuffer.fits gas

end GWBasic.Proofs.Interactive.Entry.Flow.Input
