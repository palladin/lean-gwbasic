import GWBasic.Proofs.Interactive.Loop.Name
import GWBasic.Proofs.Interactive.Loop.Region
import GWBasic.Proofs.Interactive.Loop.Scratch
import GWBasic.Proofs.Interactive.Control.FrameWrite

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Packed Arithmetic
open Spec (NumericType Counter Header)
open Stack (base Retains Parameters tagOf)
open Assignment (name)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {stop n : Nat} {i : Nat} {j : Fin 26}
  {kind : NumericType} {rs : List XReg} {hdr : Header} {exit : Spec.Cursor}

def counter (h : Header) (p exit : Spec.Cursor) : Counter :=
  ⟨h.name,h.bound,h.stride,p,exit⟩

/-- Before the search, the header has computed all three values.
Only the start value sits outside the frame, at address 880. -/
structure Data (h : Header) (m : CPU.State) (i : Nat) (j : Fin 26) (kind : NumericType) : Prop where
  typed : h.start.kind = kind
  first : At m 880 h.start
  tag : bytesAt m i [tagOf j kind]
  params : ∀ p exit, Parameters (counter h p exit) m i j kind

theorem Data.transfer (data : Data hdr m i j kind)
    (keep : ∀ {a bs}, bytesAt m a bs →
      (i ≤ a ∧ a+bs.length ≤ i+2 ∨ i+8 ≤ a ∧ a+bs.length ≤ i+12 ∨
       i+15 ≤ a ∧ a+bs.length ≤ i+20 ∨ 880 ≤ a ∧ a+bs.length ≤ 888) → bytesAt t a bs) :
    Data hdr t i j kind := by
  refine ⟨data.typed,keep data.first ?_,keep data.tag (by simp <;> omega),?_⟩
  · rw [span]; have := Packed.size_le hdr.start.kind; omega
  intro p exit
  have v := data.params p exit
  have short := narrowBytes v.narrow
  refine ⟨v.name,v.narrow,v.boundKind,v.stepKind,keep v.width (by simp <;> omega),
    keep v.bound ?_,keep v.sign (by simp <;> omega),keep v.stride ?_⟩
  · rw [span,v.boundKind]; omega
  rw [span,v.stepKind]; omega

structure Prepared (s : Spec.State) (p : Spec.Cursor) (h : Header) (m : CPU.State)
    (j : Fin 26) (kind : NumericType) : Prop where
  room : s.stack.length < Spec.frameLimit
  ptr : m.get .X8 = .ofNat 64 (base s.stack.length)
  dest : m.get .X2 = .ofNat 64 (slot j kind)
  data : Data h m (base s.stack.length) j kind
  saved : Stack.Saved s.work.lines p m (base s.stack.length)

theorem Prepared.keep (a : Prepared s p hdr m j kind) (fr : Frame m t rs)
    (ptr : XReg.X8 ∉ rs := by decide) (dst : XReg.X2 ∉ rs := by decide) :
    Prepared s p hdr t j kind := by
  have keep : Stack.Keep m t (base s.stack.length+24) := fun buf _ => buf.same fr.mem
  exact ⟨a.room,(fr.reg _ ptr).trans a.ptr,(fr.reg _ dst).trans a.dest,
    a.data.transfer (fun mem _ => mem.same fr.mem),keep.saved a.saved (Nat.le_add_right _ _)⟩

abbrev markRegs : List XReg := [.X0,.X3,.X27]

private def putByte (m : CPU.State) (index : Word) (b : UInt8) :=
  ((m.put .X0 index).put .X27 (mask index)).write (mask index) b

private theorem markByte (fit : i < 65536) (b : UInt8) :
    Writes m (putByte m (.ofNat 64 i) b) i [b] markRegs := by
  unfold putByte
  rw [small_mask fit]
  apply Writes.before (Writes.byte _)
  keep_registers

both_images
verify_pc L.matchingNext_4 .. L.matchingNext_32

theorem mark (ptr : m.get .X8 = .ofNat 64 i) (fit : i+24 ≤ 496)
    (pos : m.get .X4 = .ofNat 64 n) (small : n < 65536) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.matchingNext_4 m = exec gas pc%L.matchingNext_36 t ∧
      Writes m t (i+12) (Stack.word n) markRegs := by
  let a := putByte m (.ofNat 64 (i+12)) n.toUInt8
  let b := (a.put .X0 256).put .X3 (m.get .X4 / 256)
  let t := putByte b (.ofNat 64 (i+13)) (n/256).toUInt8
  have fr : Frame a b markRegs := by unfold b; keep_registers
  have low := markByte (m := m) (by omega : i+12 < 65536) n.toUInt8
  have high := markByte (m := b) (by omega : i+13 < 65536) (n/256).toUInt8
  refine ⟨t,?_,low.join (high.before fr)⟩
  loop_pc L.matchingNext_4 .. L.matchingNext_32
  simp only [t,b,a,putByte,get_put,get_write,ite_true,reduceCtorEq,ite_false,ptr,pos,
    show (12 : Word) = 12#64 by rfl,show (13 : Word) = 13#64 by rfl,
    show (256 : Word) = 256#64 by rfl,← BitVec.ofNat_add,
    Store.lowByte (by omega : n < 2^64),Store.highByte (by omega : n < 2^64),Nat.shiftRight_eq_div_pow]

end_images

theorem prepareExit (a : Prepared s p hdr m j kind) (h : Status s exit stop m 1)
    (cur : Cursor stop exit.body m) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.matchingNext_4 m = exec gas pc%L.matchingNext_36 t ∧
      Prepared s p hdr t j kind ∧ Status s exit stop t 1 ∧ Cursor stop exit.body t ∧
      bytesAt t (base s.stack.length+12) (Stack.word (address stop exit.body)) := by
  have fit := room a.room
  obtain ⟨t,run,w⟩ := mark a.ptr fit cur.ptr cur.fits gas
  have len : (Stack.word (address stop exit.body)).length = 2 := rfl
  obtain ⟨ht,ct⟩ := scratch h cur w (.inl ⟨Nat.le_add_right _ _,by omega⟩)
  have st := a.data.transfer (t := t) (fun mem pos => w.preserve (by omega) mem (by omega) (by omega))
  obtain ⟨endPos,zs,row,buf,edge,src,origin,mem⟩ := a.saved
  have keep : Retains s.stack.length m t :=
    Retains.write w h.active.frames.fits (.inl ⟨Nat.le_add_right _ _,by omega⟩)
  refine ⟨t,run,⟨a.room,(w.reg _ (by decide)).trans a.ptr,(w.reg _ (by decide)).trans a.dest,
    st,endPos,zs,row,keep.buffer buf,edge,src,origin,?_⟩,ht,ct,w.bytes (by omega)⟩
  apply w.preserve (by omega) mem
  · change base s.stack.length+2+6 ≤ 65536; omega
  left
  change base s.stack.length+2+6 ≤ _; omega

theorem commit (a : Prepared s p hdr m j kind) (h : Status s exit stop m 1)
    (buf : Buffer stop exit.body m)
    (pos : bytesAt m (base s.stack.length+12) (Stack.word (address stop exit.body)))
    (valid : mismatch exit.body hdr.name = false) :
    Status {s with stack := .loop (counter hdr p exit) :: s.stack} exit stop m := by
  have old := h.active
  obtain ⟨row,origin,_⟩ := Stack.originInfo h
  have params := a.data.params p exit
  have ne : tagOf j kind ≠ 0 := by
    have nonzero : ∀ i : Fin 26, tagOf i kind ≠ 0 := by cases kind <;> decide +kernel
    exact nonzero j
  have cell : Stack.Cell s.work.lines m (base s.stack.length) (.loop (counter hdr p exit)) := by
    refine .loop ne a.data.tag a.saved ⟨j,kind,stop,row,rfl,params,buf,h.source,origin,pos,?_⟩
    intro x ys parsed
    change Spec.variable? exit.body = _ at parsed
    simp [mismatch,parsed] at valid
    exact valid
  exact ⟨⟨old.valid,old.stored,old.limit,old.width,old.column,old.direct,
    ⟨a.room,old.frames.size,.cons cell old.frames.cells⟩,old.location⟩,h.place,h.source⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
