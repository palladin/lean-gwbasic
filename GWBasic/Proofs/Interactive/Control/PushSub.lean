import GWBasic.Proofs.Interactive.Control.FrameMemory

namespace GWBasic.Proofs.Interactive.Entry.Flow.Stack

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {stop : Nat} {xs ys : Code}

verify_pc L.saveSub .. L.saveSub_20

variable {i : Nat}

private theorem tag (ptr : m.get .X8 = .ofNat 64 i) (fit : i < 65536) (gas : Nat) :
    ∃ t, exec (gas+4) pc%L.saveSub_4 m = exec gas pc%L.pushFrame t ∧
      Writes m t i [0] [.X0,.X27,.X30] ∧ CPU.returnPC t .X30 = pc%L.saveSub_20 := by
  execute_pc L.saveSub_4 .. L.saveSub_16
  simp only [get_put,ite_true,ptr,small_mask fit]
  refine ⟨_,rfl,?_,?_⟩
  · apply Writes.after _ (Frame.refl.put (by decide))
    apply Writes.before (Writes.byte 0)
    keep_registers
  · rw [CPU.returnPC,get_put,ite_eq_left rfl]; rfl

theorem pushSub (h : Status s p stop m) (cur : Cursor stop xs m)
    (edge : Boundary xs ys) (src : Reach ys)
    (ptr : m.get .X8 = .ofNat 64 (base s.stack.length)) (room : s.stack.length < Spec.frameLimit)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+36) pc%L.saveSub_4 m = exec g pc%L.seekLine t ∧
      Status {s with stack := .sub {p with body := ys} :: s.stack} p stop t ∧ t.get .X17 = m.get .X17 := by
  let i := base s.stack.length
  have fit : i + 24 ≤ 496 := by unfold i base; unfold Spec.frameLimit at room; omega
  have low : 256 ≤ i := Nat.le_add_right _ _
  obtain ⟨row,origin,record,sr,sl,noLine⟩ := originInfo h
  obtain ⟨a,step,first,ret⟩ := tag ptr (by change i < _; omega) (gas+32)
  obtain ⟨b,moreSize,size⟩ := pushSize ((first.reg _ (by decide)).trans ptr) room (gas+28)
  have reg (r : XReg) (free : r ∉ [XReg.X0,.X27,.X30]) : b.get r = m.get r :=
    (size.reg r (fun e => free (List.mem_append_left [XReg.X30] e))).trans (first.reg r free)
  have pos := (reg .X4 (by decide)).trans cur.ptr
  obtain ⟨j,t,left,saved,w,kept⟩ := saveCursor (p := p) ((reg _ (by decide)).trans ptr)
    (by change i + 7 < _; omega) pos cur.toBuffer.fits
    ((reg _ (by decide)).trans h.active.direct)
    (record.imp_left ((reg _ (by decide)).trans ·))
    (fun l eq => (reg _ (by decide)).trans (h.active.location l eq).2) sr sl noLine (gas+1)
  obtain ⟨g,rfl⟩ := splitGas j 1
  rw [size.ret,ret,more (step%L.saveSub_20 _)] at saved
  have fits := h.active.frames.fits
  have len : i+2 + (savedBytes (address stop xs) row (p.line.getD 0)).length ≤ 496 := by
    change i+2+6 ≤ 496; omega
  have retain : Retains s.stack.length m t :=
    Retains.trans (Retains.trans (Retains.write first fits (.inl ⟨Nat.le_refl _,by change i+1 ≤ 496; omega⟩))
      (Retains.write size fits (.inr ⟨rfl,rfl⟩)))
      (Retains.write w fits (.inl ⟨Nat.le_add_right _ _,len⟩))
  have top : bytesAt t i [0] := by
    apply w.preserve (by omega)
    · apply size.preserve (by simp)
      · exact first.bytes (by change i+1 ≤ 65536; omega)
      · change i+1 ≤ 65536; omega
      · left; change i+1 ≤ 877; omega
    · change i+1 ≤ 65536; omega
    · left; change i+1 ≤ i+2; omega
  have st : Represents s.work.lines (.sub {p with body := ys} :: s.stack) t := by
    refine ⟨room, ?_, .cons (.sub top ⟨stop,xs,row,retain.buffer cur.toBuffer,edge,src,
      origin,w.bytes (by omega)⟩) (retain.cells h.active.frames.cells)⟩
    exact w.preserve (by omega) (size.bytes (by simp)) (by simp) (.inr (by omega))
  refine ⟨g,t,by omega,step.trans (moreSize.trans saved),retain.status h st ?_ ?_,
    (w.reg _ (by decide)).trans (reg _ (by decide))⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (w.reg _ (by decide)).trans (reg _ (by decide))
  · intro ne
    exact ⟨(kept ne).1.trans (reg _ (by decide)),(kept ne).2.trans (reg _ (by decide))⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Stack
