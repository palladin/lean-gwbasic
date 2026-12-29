import GWBasic.Proofs.Interactive.Loop.Launch

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Value NumericType Header)
open Packed Arithmetic
open Stack (base Retains)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {xs : Code}
  {j : Fin 26} {kind : NumericType} {a : Nat} {bs : List UInt8} {hdr : Header} {start : Value}

verify_pc L.saveStride_56 .. L.saveStride_68

/-- Save the continuation and reserve its frame. The old frames remain
the logical stack until the matching NEXT has been validated. -/
theorem push (h : Status s p stop m) (cur : Cursor stop xs m)
    (src : Reach xs) (edge : Boundary xs p.body)
    (data : Data hdr m (base s.stack.length) j kind)
    (ptr : m.get .X8 = .ofNat 64 (base s.stack.length))
    (dest : m.get .X2 = .ofNat 64 (slot j kind))
    (space : s.stack.length < Spec.frameLimit) (lo : reserve p+35 ≤ gas) :
    Sim (launch p s hdr) (exec gas pc%L.saveStride_56 m) := by
  let i := base s.stack.length
  have fit : i+24 ≤ 496 := room space
  have low : 256 ≤ i := Nat.le_add_right _ _
  obtain ⟨row,origin,record,sr,sl,noLine⟩ := Stack.originInfo h
  let a := m.put .X30 pc%L.saveStride_60
  have fa : Frame m a [.X30] := Frame.refl.put (by decide)
  obtain ⟨l,rfl⟩ := splitGas gas 1
  obtain ⟨k,rfl⟩ := splitGas l 4
  obtain ⟨b,step,sz⟩ := Stack.pushSize ((fa.reg _ (by decide)).trans ptr) space k
  have reg (r : XReg) (free : r ∉ [XReg.X0,.X27,.X30]) : b.get r = m.get r :=
    (sz.reg r (fun e => free (List.mem_append_left [XReg.X30] e))).trans
      (fa.reg r (by simp at free; simp [free]))
  obtain ⟨q,rfl⟩ := splitGas k 27
  obtain ⟨fuel,t,left,saved,w,kept⟩ := Stack.saveCursor (p := p) ((reg _ (by decide)).trans ptr)
    (by change i + 7 < _; omega) ((reg _ (by decide)).trans cur.ptr) cur.toBuffer.fits
    ((reg _ (by decide)).trans h.active.direct)
    (record.imp_left ((reg _ (by decide)).trans ·))
    (fun n eq => (reg _ (by decide)).trans (h.active.location n eq).2) sr sl noLine q
  rw [sz.ret,show CPU.returnPC a .X30 = pc%L.saveStride_60 by
    unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]; rfl] at saved
  have fits := h.active.frames.fits
  have len : (Stack.savedBytes (address stop xs) row (p.line.getD 0)).length = 6 := rfl
  have retain : Retains s.stack.length m t :=
    Retains.trans (Retains.trans (Retains.same fa.mem) (Retains.write sz fits (.inr ⟨rfl,rfl⟩)))
      (Retains.write w fits (.inl ⟨Nat.le_add_right _ _,by unfold i at fit; omega⟩))
  have st : Stack.Represents s.work.lines s.stack t 1 :=
    ⟨fits,w.preserve (by unfold i at fit; omega) (sz.bytes (by simp)) (by simp)
      (.inr (by unfold i at fit; omega)),retain.cells h.active.frames.cells⟩
  have ctx : Status s p stop t 1 := by
    refine retain.status h st ?_ ?_
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        exact (w.reg _ (by decide)).trans (reg _ (by decide))
    · intro ne
      exact ⟨(kept ne).1.trans (reg _ (by decide)),(kept ne).2.trans (reg _ (by decide))⟩
  have ct : Cursor stop xs t := ⟨retain.buffer cur.toBuffer,
    (w.reg _ (by decide)).trans ((reg _ (by decide)).trans cur.ptr),
    (w.reg _ (by decide)).trans ((reg _ (by decide)).trans cur.val)⟩
  have dt : Data hdr t i j kind := by
    apply data.transfer
    intro start bs mem safe
    unfold i at fit
    exact w.preserve (by omega)
      (sz.preserve (by simp) (mem.same fa.mem) (by omega) (by simp; omega)) (by omega) (by omega)
  have prep : Prepared s p hdr t j kind :=
    ⟨space,(w.reg _ (by decide)).trans ((reg _ (by decide)).trans ptr),
      (w.reg _ (by decide)).trans ((reg _ (by decide)).trans dest),dt,
      stop,xs,row,ct.toBuffer,edge,h.source,origin,w.bytes (by unfold i at fit; omega)⟩
  obtain ⟨z,rfl⟩ := splitGas fuel 3
  rw [more (step%L.saveStride_56 _),step,saved]
  execute_pc L.saveStride_60 .. L.saveStride_68
  have fr : Frame t ((t.put .X6 0).put .X5 0) [.X6,.X5] := by keep_registers
  exact findNext (prep.keep fr) (ctx.keep fr) (ct.keep fr) src edge
    (by simp [get_put]) (by simp [get_put]) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
