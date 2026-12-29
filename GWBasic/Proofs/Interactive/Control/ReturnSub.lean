import GWBasic.Proofs.Interactive.Control.GoTo
import GWBasic.Proofs.Interactive.Control.PopSub
import GWBasic.Proofs.Interactive.Control.Restore
import GWBasic.Proofs.Interactive.Control.Alternative

namespace GWBasic.Proofs.Interactive.Entry.Flow.Subroutine

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {xs : Code}

verify_pc L.returnSub
verify_pc L.findSub_32 .. L.resumeFrame_4

variable {resume : Spec.Cursor} {i : Nat}

private theorem boundary :
    Test.Chain .X1 pc%L.findSub_56 pc%L.findSub_32 (boundaryTests pc%L.resumeFrame) := by
  test_chain L.findSub_32 to L.findSub_56

private theorem resumeSaved (act : Active s p.line m) (saved : Stack.Saved s.work.lines resume m i)
    (ptr : m.get .X8 = .ofNat 64 i) (fit : i+7 < 65536) (lo : 66032 ≤ gas) :
    Sim (Spec.advance .terminal s resume) (exec gas pc%L.resumeFrame m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 1
  obtain ⟨g,t,endPos,ys,left,step,h,place,cur,edge,src,_⟩ :=
    Stack.restore act saved ptr fit pc%L.resumeFrame_4 (by omega : 66001+29 ≤ j)
  obtain ⟨k,rfl⟩ := splitGas g 1
  have enter : exec j pc%L.restoreFrame (m.put .X30 pc%L.resumeFrame_4) = _ := step
  rw [more (step%L.resumeFrame _),enter,more (step%L.resumeFrame_4 _)]
  exact afterStatement h place src cur edge (by omega)

private theorem returning (fixLine : Correction) (h : Status s p stop m) (cur : Cursor stop xs m)
    (saved : Stack.Saved s.work.lines resume m i)
    (ptr : m.get .X8 = .ofNat 64 i) (fit : i+7 < 65536) (lo : 1160100 ≤ gas) :
    Sim (if (splitArgs xs).1.isEmpty then Spec.advance .terminal s resume else
      match Spec.lineNumber (splitArgs xs).1 with
      | some (n,_) => Spec.jump .terminal s p n
      | none => Spec.report .terminal s p.line .syntaxError)
      (exec gas pc%L.findSub_32 m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 6
  obtain ⟨g,t,left,step,fr,next⟩ := cur.tests boundary j
  rw [boundary_select cur.ok] at step
  have check : exec (j+6) pc%L.findSub_32 m = _ := step
  rw [check]
  simp only [List.isEmpty_iff]
  by_cases empty : (splitArgs xs).1 = []
  · rw [ite_eq_left empty,ite_eq_left empty]
    obtain ⟨stop,ys,row,buf,edge,src,place,mem⟩ := saved
    exact resumeSaved (p := p) (h.keep fr).active
      ⟨stop,ys,row,buf.keep fr.mem,edge,src,place,mem.same fr.mem⟩
      ((fr.reg _ (by decide)).trans ptr) fit (by omega)
  rw [ite_eq_right empty,ite_eq_right empty]
  obtain ⟨k,rfl⟩ := splitGas g 1
  rw [more (step%L.findSub_56 _)]
  exact gotoTarget fixLine (h.keep fr) next (by omega)

private theorem unwind (fixLine : Correction) (h : Status s p stop m) (cur : Cursor stop xs m)
    (fs : List Spec.Frame) (stack : s.stack = fs) (lo : 1160110+18*fs.length ≤ gas) :
    Sim (Spec.returnSub .terminal s p (splitArgs xs).1) (exec gas pc%L.findSub m) := by
  induction fs generalizing s m gas with
  | nil =>
    obtain ⟨k,rfl⟩ := splitGas gas 8
    obtain ⟨t,run,fr,_⟩ := Stack.find.run h k
    rw [run,ite_eq_left stack,Spec.returnSub,stack]
    exact report (d := .returnWithoutGoSub) (h.keep fr).active (.inl (by decide)) (by omega)
  | cons f fs ih =>
    rw [List.length_cons] at lo
    obtain ⟨j,rfl⟩ := splitGas gas 8
    obtain ⟨t,run,fr,ptr⟩ := Stack.find.run h j
    rw [run,ite_eq_right (by simp [stack])]
    rw [stack,List.length_cons,show 232+24*(fs.length+1) = Stack.base fs.length by unfold Stack.base; omega] at ptr
    obtain ⟨k,rfl⟩ := splitGas j 10
    obtain ⟨u,pop,act,after,cell,pos⟩ := Stack.popSub (h.keep fr) (cur.keep fr) stack ptr k
    rw [pop,Spec.returnSub,stack]
    cases f with
    | sub resume =>
      cases cell with
      | sub tag saved =>
        have bound := h.active.frames.fits
        rw [stack,List.length_cons] at bound
        unfold Spec.frameLimit at bound
        exact returning fixLine act after saved pos (by unfold Stack.base; omega) (by omega)
    | loop counter =>
      have recStep := ih act after rfl (gas := k) (by omega)
      rw [Spec.returnSub] at recStep
      exact recStep

theorem returnCorrect (fixLine : Correction) : Handle (.keyword .returnSub) := by
  intro s p stop gas m xs h start _ cur fuel
  rw [Spec.execute,parse_command start (by decide),Spec.Parser.command]
  change Sim (Spec.returnSub .terminal s {p with body := (splitArgs (spaces xs)).2}
    (splitArgs (spaces xs)).1) (exec gas pc%L.returnSub m)
  obtain ⟨j,rfl⟩ := splitGas gas 1
  obtain ⟨g,t,left,step,fr,args⟩ := Conditional.afterKeyword cur pc%L.findSub
    (by omega : 2246000 + 11500 ≤ j)
  have enter : exec j pc%L.nextChar (m.put .X30 pc%L.findSub) = _ := step
  rw [more (step%L.returnSub _),enter]
  have bound := h.active.frames.fits
  unfold Spec.frameLimit at bound
  exact unwind (p := p) fixLine (h.keep fr) args s.stack rfl (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Subroutine
