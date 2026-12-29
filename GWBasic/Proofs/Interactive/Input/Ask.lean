import GWBasic.Proofs.Interactive.Input.Emit
import GWBasic.Proofs.Interactive.Input.Saved
import GWBasic.Proofs.Interactive.Input.Targets

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code spaces)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop : Nat} {xs ys : Code}
  {text : String}

/-- The selected prompt and the cursor of the first variable determine
the entire request, including the continuation after the last name. -/
def request (p : Spec.Cursor) (text : String) (ys : Code) :=
  (Spec.targets (splitArgs ys).1).map fun names =>
    Spec.Request.mk text names {p with body := (splitArgs ys).2}

def parsed (p : Spec.Cursor) (xs : Code) :=
  Spec.inputRequest (splitArgs (spaces xs)).1 {p with body := (splitArgs (spaces xs)).2}

def response (s : Spec.State) (p : Spec.Cursor) (xs : Code) :=
  match parsed p xs with
  | none => Spec.report .terminal s p.line .syntaxError
  | some req => Spec.ask s req

structure Saved (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (xs : Code) (m : CPU.State) : Prop where
  status : Status s p stop m
  buf : Buffer stop (.keyword .input :: xs) m
  src : Reach (.keyword .input :: xs)
  original : ∃ row, Stack.Origin s.work.lines stop p.line p.following row ∧
    bytesAt m 890 (Stack.savedBytes (address stop (.keyword .input :: xs)) row (p.line.getD 0))

theorem Saved.keep {rs : List XReg} (h : Saved s p stop xs m) (fr : Frame m t rs)
    (free : ∀ q ∈ live ++ [.X10], q ∉ rs := by decide) : Saved s p stop xs t := by
  obtain ⟨row,origin,mem⟩ := h.original
  exact ⟨h.status.keep fr free,h.buf.keep fr.mem,h.src,row,origin,mem.same fr.mem⟩

private theorem captured (h : Saved s p stop xs m) (cur : Cursor stop ys m)
    (prompt : Prompt m text) (w : Writes m t 896 (Stack.word (address stop ys)) storeRegs) :
    Saved s p stop xs t ∧ Cursor stop ys t ∧ Prompt t text := by
  have fit : 896+(Stack.word (address stop ys)).length ≤ 898 := Nat.le_refl _
  have keep : Stack.Retains s.stack.length m t := retain w (by decide) fit _ h.status.active.frames.fits
  obtain ⟨row,origin,mem⟩ := h.original
  refine ⟨⟨preserved h.status w (by decide) fit ?_ (fun _ => ⟨w.reg _ (by decide),w.reg _ (by decide)⟩),
    keep.buffer h.buf,h.src,row,origin,w.preserve (by omega) mem ?_ (.inl (Nat.le_refl _))⟩,
    ⟨keep.buffer cur.toBuffer,(w.reg _ (by decide)).trans cur.ptr,(w.reg _ (by decide)).trans cur.val⟩,?_⟩
  · intro q hq; apply w.reg
    simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> decide
  · change 896 ≤ 65536; decide
  obtain ⟨i,bs,q,low,limit,buf,a,b,c,eq⟩ := prompt.ready
  refine ⟨i,bs,q,low,limit,?_,(w.reg _ (by decide)).trans a,
    (w.reg _ (by decide)).trans b,(w.reg _ (by decide)).trans c,eq⟩
  rcases low with rfl | bound
  · exact bytesAt.nil
  exact w.preserve (by omega) buf (by omega) (.inr (by omega))

theorem ask (fixLine : Correction) (h : Saved s p stop xs m) (cur : Cursor stop ys m)
    (src : Reach ys) (prompt : Prompt m text)
    (parse : parsed p xs = request p text ys)
    (resume : (splitArgs (spaces xs)).2 = (splitArgs ys).2) (lo : 1200000 ≤ gas) :
    Sim (response s p xs) (exec gas pc%L.inputTargets m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 8
  obtain ⟨a,step,w⟩ := storeTargets cur j
  obtain ⟨ctx,next,msg⟩ := captured h cur prompt w
  obtain ⟨g,b,left,run,fr⟩ := validate next src (by omega : 1160000+25100 ≤ j)
  rw [step,run,response,parse,request]
  cases names : Spec.targets (splitArgs ys).1 with
  | none =>
    rw [ite_eq_right (by decide)]
    exact fixLine (ctx.status.keep fr) left
  | some vars =>
    rw [ite_eq_left (by rfl)]
    obtain ⟨k,t,spare,out,ft⟩ := emit (msg.keep fr) (by omega : 7+590000 ≤ g)
    obtain ⟨u,rfl⟩ := splitGas k 7
    obtain ⟨z,wait,flag,current,limit⟩ := waitForInput t u
    rw [out,wait]
    apply Match.output
    have saved := (ctx.keep fr).keep ft
    obtain ⟨row,origin,mem⟩ := saved.original
    have held := ((next.toBuffer.keep fr.mem).keep ft.mem)
    have addr : bytesAt t 896 (Stack.word (address stop ys)) :=
      (w.bytes (by change 898 ≤ 65536; decide)).same (ft.mem.trans fr.mem)
    refine .next (.answer (s := {s with column := 0, pending := .answer ⟨text,vars,{p with body := (splitArgs ys).2}⟩})
      ⟨s,t,stop,row,xs,ys,rfl,saved.status.active,origin,saved.buf,saved.src,mem,?_,resume,
       held,src,addr,names,rfl,flag,current,limit⟩ LineOK.empty)
    rw [parsed,request,resume,names] at parse
    exact parse

end GWBasic.Proofs.Interactive.Entry.Flow.Input
