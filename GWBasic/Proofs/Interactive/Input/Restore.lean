import GWBasic.Proofs.Interactive.Input.Tokenize
import GWBasic.Proofs.Interactive.Input.Command
import GWBasic.Proofs.Interactive.Control.Restore

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code)

variable {s : Spec.State} {req : Spec.Request} {m t : CPU.State} {gas budget i : Nat} {stop : Nat}
  {zs : Code} {rs : List XReg}

/-- State protected by the reply scanner. X4, X10, X12 and X24
are reconstructed from the six saved bytes, even after a retry. -/
def Suspension (s : Spec.State) (req : Spec.Request) (m : CPU.State) : Prop :=
  SavedInput s req fun a => Intact a m ∧ m.get .X13 = 0

theorem Suspension.keep (h : Suspension s req m) (fr : Frame m t rs)
    (ok : ∀ r ∈ [XReg.X9,.X11,.X13], r ∉ rs := by decide) : Suspension s req t := by
  obtain ⟨old,a,stop,row,cs,ds,eq,act,ori,buf,src,mem,parse,rest,var,reach,ptr,names,tail,k,z⟩ := h
  exact ⟨old,a,stop,row,cs,ds,eq,act,ori,buf,src,mem,parse,rest,var,reach,ptr,names,tail,
    ⟨fun b lo hi => (k.bytes b lo hi).same fr.mem,(fr.reg _ (ok _ (by decide))).trans k.current,
      (fr.reg _ (ok _ (by decide))).trans k.limit⟩,(fr.reg _ (ok _ (by decide))).trans z⟩

structure TargetsAt (req : Spec.Request) (stop : Nat) (zs : Code) (m : CPU.State) : Prop where
  buf : Buffer stop zs m
  reach : Reach zs
  ptr : bytesAt m 896 (Stack.word (address stop zs))
  names : Spec.targets (splitArgs zs).1 = some req.names
  rest : (splitArgs zs).2 = req.resume.body

def Restored (s : Spec.State) (req : Spec.Request) (m : CPU.State) : Prop :=
  ∃ (stop : Nat) (xs ys : Code), Active s req.resume.line m ∧
    Place s.work m stop req.resume.line req.resume.following ∧
    Cursor stop (.keyword .input :: xs) m ∧ Reach (.keyword .input :: xs) ∧
    parsed req.resume xs = some req ∧ TargetsAt req stop ys m

theorem restore (h : Suspension s req m) (pc : Int64) (lo : budget+29 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.restoreFrame
      ((m.put .X8 888).put .X30 pc.toUInt64.toBitVec) = exec g pc t ∧
      Frame m t ([.X8,.X30] ++ Stack.readFrameRegs) ∧ Restored s req t := by
  obtain ⟨old,a,stop,row,cs,ds,rfl,act,ori,buf,src,mem,parse,rest,var,reach,ptr,names,tail,k,z⟩ := h
  obtain ⟨sr,sl,zero,num⟩ := Stack.originBounds (p := req.resume) act ori
  let u := (m.put .X8 888).put .X30 pc.toUInt64.toBitVec
  have call : Frame m u [.X8,.X30] := by unfold u; keep_registers
  obtain ⟨j,rfl⟩ := splitGas gas 21
  obtain ⟨b,first,fb,pos,recAddr,line⟩ := Stack.readFrame
    (m := u) (i := 888) (by simp [u,get_put]) (by decide) buf.fits sr sl
    ((k.bytes mem (by decide) (by simp [Stack.savedBytes,Stack.word])).same call.mem) j
  obtain ⟨l,rfl⟩ := splitGas j 5
  obtain ⟨g,c,left,second,fc,kind⟩ := Stack.restoreMode recAddr sr zero l
  obtain ⟨i,rfl⟩ := splitGas g 3
  have fr := fb.trans (fc.weaken (by decide))
  obtain ⟨t,third,ft,cur⟩ := readToken ((k.buffer buf).keep (fr.mem.trans call.mem))
    ((fc.reg _ (by decide)).trans pos) i
  rw [fr.ret,show CPU.returnPC u .X30 = pc by unfold CPU.returnPC u; rw [get_put,ite_eq_left rfl]] at third
  have all : Frame m t ([.X8,.X30] ++ Stack.readFrameRegs) :=
    (call.weaken (by decide)).trans ((fr.trans (ft.weaken (by decide))).weaken (by decide))
  have keep : Intact a t := ⟨fun b lo hi => (k.bytes b lo hi).same all.mem,
    (all.reg _ (by decide)).trans k.current,(all.reg _ (by decide)).trans k.limit⟩
  have rowEq := (ft.reg .X10 (by decide)).trans ((fc.reg _ (by decide)).trans recAddr)
  have lineEq := (ft.reg .X12 (by decide)).trans ((fc.reg _ (by decide)).trans line)
  refine ⟨i,t,by omega,first.trans (second.trans third),all,stop,cs,ds,?_,?_,cur,src,?_,
    keep.buffer var,reach,keep.bytes ptr (by decide) (by simp [Stack.word]),names,tail⟩
  · refine ⟨act.valid,keep.stored act.stored,keep.limit.trans act.limit,Nat.zero_le _,
      (all.reg _ (by decide)).trans z,(ft.reg _ (by decide)).trans kind,?_,?_⟩
    · apply act.frames.preserve
      intro i bs b range
      exact keep.bytes b (by omega) (by omega)
    intro n eq
    exact ⟨num n eq,by simpa [eq] using lineEq⟩
  · generalize req.resume = p at ori ⊢
    cases p with
    | mk loc body following =>
      dsimp only at ori ⊢
      cases ori with
      | direct high => exact .direct high
      | stored split endPtr => exact .stored split rowEq endPtr
  · unfold parsed splitArgs
    rw [rest]
    exact parse

end GWBasic.Proofs.Interactive.Entry.Flow.Input
