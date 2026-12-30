import GWBasic.Proofs.Text.Listing.Accept

/-! LIST polls before writing a line. EDIT skips that poll, since it
is already filling the keyboard buffer. Both pass the same pair of
range checks. -/

namespace GWBasic.Proofs.Text.Control.Listing

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (start first before after records)
open Interactive.Entry (Frame located get_put compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {pc pc' : Int64}
  {s t : CPU.State} {m u : MachineState} {n gas : Nat} {pre post : List Row} {r : Row} {P : Invariant}


open Interactive.Entry (compared_ge compared_eq get_compared)

verify_text L.listNext .. L.listNext_24
verify_text L.editTarget .. L.editLine_32
verify_text L.device_edit .. L.device_edit

theorem within (live : Live w env shadow pc s m)
    (position : Position w shadow pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre)) :
    ¬s.get .X11 ≤ s.get .X10 := by
  obtain ⟨lim,fit,_⟩ := live.suffix position
  rw [lim,base,Interactive.Entry.Store.ofNat_ge (by omega) (by omega)]
  rw [show records ((r::post).map Row.encoded) = record r.encoded ++ records (post.map Row.encoded)
      from rfl, List.length_append, Interactive.Entry.Store.Extended.record_length]
  omega

theorem gate (beforeEnd : ¬s.get .X11 ≤ s.get .X10) (beforeLast : s.get .X5 ≤ s.get .X8)
    (gas : Nat) :
    ∃ t, Frame s t [] ∧ exec (gas+6) textpc%L.listNext s =
      exec gas (if s.get .X24 = 3 then textpc%L.writeLine else textpc%L.listNext_24) t := by
  rw [more (textstep%L.listNext _),BitVec.shiftLeft_zero,more (textstep%L.listNext_4 _),compared_ge,
    ite_eq_right (by simpa using beforeEnd), more (textstep%L.listNext_8 _), BitVec.shiftLeft_zero,
    more (textstep%L.listNext_12 _),compared_ge,get_compared,get_compared,ite_eq_right (by simp [beforeLast]),
    more (textstep%L.listNext_16 _),more (textstep%L.listNext_20 _),compared_eq,get_compared,get_compared]
  simp only [beq_iff_eq]
  exact ⟨_,Frame.refl.cmp.cmp.cmp,rfl⟩

private def prepare (s : CPU.State) :=
  ((s.put .X8 (s.get .X7)).put .X24 3).put .X30 textpc%L.editLine_32

private theorem start (live : Live w env shadow textpc%L.editLine_20 s m) (gas : Nat) :
    ∃ u, Live w env shadow textpc%L.editLine_32 (prepare s) u ∧
      Console.cycle .terminal (gas+4) (.running none m) =
        Console.cycle .terminal gas (.running (some #[]) u) := by
  have fr : Frame s (prepare s) [.X8,.X24,.X30] := by unfold prepare;keep_registers
  have path : exec (gas+4) textpc%L.editLine_20 s =
      exec (gas+1) textpc%L.device_edit (prepare s) := by
    rw [more (textstep%L.editLine_20 _),more (textstep%L.editLine_24 _),more (textstep%L.editLine_28 _)]
    rfl
  obtain ⟨b,rep,kept,_,same⟩ := Block.reaches live.here.rep
    (path.trans (Block.exit (region := region) (by decide +kernel) _ _))
  obtain ⟨u,actual,next,upper⟩ := Block.single rep
    (by change (textpc%L.device_edit : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.device_edit _)
  have link : CPU.returnPC (prepare s) .X30 = textpc%L.editLine_32 := by
    rw [CPU.returnPC,prepare,get_put,ite_eq_left rfl];rfl
  rw [link] at next
  refine ⟨u,live.move fr next (kept.trans upper),?_⟩
  rw [same,running,running,advance,actual]

theorem found (live : Live w env shadow textpc%L.editLine_20 s m)
    (p : Position w shadow pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (num : s.get .X5 = .ofNat 64 r.number) (value : s.get .X7 = .ofNat 64 r.number)
    (budget : 490015 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.prefill w r.source))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 11
  obtain ⟨b,atNext,same⟩ := start live (k+7)
  have fr : Frame s (prepare s) [.X8,.X24,.X30] := by unfold prepare;keep_registers
  have beforeEnd := within atNext p ((fr.reg _ (by decide)).trans base)
  have max : (prepare s).get .X5 ≤ (prepare s).get .X8 := by simp [prepare,get_put,value,num]
  obtain ⟨t,keep,path⟩ := gate beforeEnd max k
  have edit : (prepare s).get .X24 = 3 := by simp [prepare,get_put]
  rw [ite_eq_left edit] at path
  have next : exec (k+7) textpc%L.editLine_32 (prepare s) = exec k textpc%L.writeLine t := by
    rw [more (textstep%L.editLine_32 _),path]
  obtain ⟨u,rep,upper,_,done⟩ := Block.reachesCaptured atNext.here.rep #[]
    (next.trans (Block.exit (region := region) (by decide +kernel) k t))
  have all := fr.trans (keep.weaken (by decide))
  rw [same,done]
  exact editRow (atNext.move keep rep upper) p ((all.reg _ (by decide)).trans base)
    ((all.reg _ (by decide)).trans num) ((keep.reg _ (by decide)).trans edit) (by omega)


end GWBasic.Proofs.Text.Control.Listing
