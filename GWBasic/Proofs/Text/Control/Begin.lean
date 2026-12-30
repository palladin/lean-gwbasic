import GWBasic.Proofs.Text.Control.Enter

/-! Advancing at the program end reaches Ok. Otherwise the next
two record bytes give the little-endian line number. -/

namespace GWBasic.Proofs.Text.Control.Begin

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended
open Interactive.Entry (Frame located get_put read_put compared compared_ge splitGas)
open Kraken.AArch64 (MachineState XReg)

verify_text L.beginLine .. L.beginLine_28

def region : Block.Region where
  cut pc := pc == textpc%L.enterRecord || pc == textpc%L.ok

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

variable {w packed : Spec.Workspace} {env : Spec.Environment} {pre post : List Row} {r : Row}
  {s t : CPU.State} {m u : MachineState} {gas need : Nat}

theorem finished (live : Live w env packed textpc%L.beginLine s m)
    (position : Position w packed pre []) (pos : s.get .X10 = .ofNat 64 (address pre)) (gas : Nat) :
    ∃ t u, Frame s t [] ∧ Live w env packed textpc%L.ok t u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨limit,_,_⟩ := live.suffix position
  let t := compared s .X10 (s.get .X11)
  have path : exec (gas+2) textpc%L.beginLine s = exec gas textpc%L.ok t := by
    rw [more (textstep%L.beginLine _),BitVec.shiftLeft_zero,more (textstep%L.beginLine_4 _),
      compared_ge,ite_eq_left (by simp [limit,pos,records])]
  obtain ⟨u,actual,upper,_,run⟩ := Block.reaches live.here.rep
    (path.trans (Block.exit (region := region) (pc := textpc%L.ok) (by decide +kernel) gas t))
  have fr : Frame s t [] := Frame.refl.cmp
  exact ⟨t,u,fr,live.move fr actual upper,run⟩

abbrev headerRegs : List XReg := [.X27,.X20,.X5]

theorem load (live : Live w env packed textpc%L.beginLine s m)
    (position : Position w packed pre (r::post)) (pos : s.get .X10 = .ofNat 64 (address pre)) (gas : Nat) :
    ∃ t u, Frame s t headerRegs ∧ Live w env packed textpc%L.enterRecord t u ∧
      t.get .X10 = .ofNat 64 (address pre) ∧ t.get .X5 = .ofNat 64 r.number ∧
      Console.cycle .terminal (gas+8) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := compared s .X10 (s.get .X11)
  have line := live.recordAt position
  obtain ⟨limit,fits,_⟩ := live.suffix position
  have len : (records ((r::post).map Row.encoded)).length =
      (record r.encoded).length + (records (post.map Row.encoded)).length := List.length_append
  rw [record_length] at len
  have step : exec (gas+8) textpc%L.beginLine s = exec (gas+6) textpc%L.beginLine_8 a := by
    rw [more (textstep%L.beginLine _),BitVec.shiftLeft_zero,more (textstep%L.beginLine_4 _),
      compared_ge,ite_eq_right (by
        rw [decide_eq_true_eq,limit,pos,ofNat_ge (by omega) (by omega)]
        omega)]
  have read : ∃ t, exec (gas+6) textpc%L.beginLine_8 a = exec gas textpc%L.enterRecord t ∧
      Frame a t headerRegs ∧ t.get .X5 = .ofNat 64 r.number := by
    have mem := line.bytes
    rw [record,List.append_assoc,bytesAt.append] at mem
    have buf : bytesAt a (address pre) [r.number.toUInt8, (r.number >>> 8).toUInt8] := mem.1
    obtain ⟨lo,hi⟩ := bytesAt.cons.mp buf
    have high := (bytesAt.cons.mp hi).1
    have idx : a.get .X10 = .ofNat 64 (address pre) := pos
    have next : BitVec.ofNat 64 (address pre) + 1 = .ofNat 64 (address pre+1) := by
      rw [BitVec.ofNat_add (address pre) 1];rfl
    have small := line.small
    rw [more (textstep%L.beginLine_8 _), more (textstep%L.beginLine_12 _),
      more (textstep%L.beginLine_16 _), more (textstep%L.beginLine_20 _),
      more (textstep%L.beginLine_24 _), more (textstep%L.beginLine_28 _)]
    refine ⟨_,rfl,?_,?_⟩
    · exact (((((Frame.refl.put (by decide)).put (by decide)).put (by decide)).put
        (by decide)).put (by decide)).put (by decide)
    · simp only [get_put,read_put,idx,ite_true,show XReg.X20 ≠ .X5 by decide,
        show XReg.X27 ≠ .X5 by decide,show XReg.X27 ≠ .X10 by decide,
        show XReg.X5 ≠ .X10 by decide,show XReg.X27 ≠ .X20 by decide,
        ite_false,small_mask (show address pre < 65536 by omega),lo,next,
        small_mask (show address pre+1 < 65536 by omega),high,header (by omega : r.number ≤ 65535)]
  obtain ⟨t,path,fr,value⟩ := read
  obtain ⟨u,actual,upper,_,run⟩ := Block.reaches live.here.rep
    ((step.trans path).trans (Block.exit (region := region) (pc := textpc%L.enterRecord)
      (by decide +kernel) gas t))
  have kept : Frame s t headerRegs := (show Frame s a headerRegs from Frame.refl.cmp).trans fr
  exact ⟨t,u,kept,live.move kept actual upper,(kept.reg _ (by decide)).trans pos,value,run⟩

end GWBasic.Proofs.Text.Control.Begin
