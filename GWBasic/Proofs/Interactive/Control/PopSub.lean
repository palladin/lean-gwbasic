import GWBasic.Proofs.Interactive.Control.FrameMemory

namespace GWBasic.Proofs.Interactive.Entry.Flow.Stack

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {stop : Nat} {xs : Code}

verify_pc L.findSub .. L.findSub_28

variable {f : Spec.Frame} {fs : List Spec.Frame}

structure Lookup (pc bad ok : Int64) where
  check : Int64
  call : ∀ gas s, exec (gas+1) pc s = exec gas pc%L.topFrame (s.put .X30 check.toUInt64.toBitVec)
  test : ∀ gas s, exec (gas+2) check s =
    exec gas (if !(compared s .X8 256).ge then bad else ok) (compared s .X8 256)

def find : Lookup pc%L.findSub pc%L.noSub pc%L.findSub_12 :=
  ⟨pc%L.findSub_4,fun _ _ => more (step%L.findSub _),
    fun _ _ => (more (step%L.findSub_4 _)).trans (more (step%L.findSub_8 _))⟩

/-- Loading the byte count on an empty stack yields 232, below the
lowest legal frame address. -/
theorem Lookup.run {pc bad ok} (site : Lookup pc bad ok) (h : Status s p stop m) (gas : Nat) :
    ∃ t, exec (gas+8) pc m =
      exec gas (if s.stack = [] then bad else ok) t ∧
      Frame m t [.X30,.X0,.X8,.X27] ∧
      t.get .X8 = .ofNat 64 (232+24*s.stack.length) := by
  let a := m.put .X30 site.check.toUInt64.toBitVec
  have fr : Frame m a [.X30] := Frame.refl.put (by decide)
  obtain ⟨t,run,ft,ptr⟩ := top (h.keep fr).active.frames (gas+2)
  rw [show CPU.returnPC a .X30 = site.check by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]] at run
  have fits := h.active.frames.fits
  unfold Spec.frameLimit at fits
  have cmp : (compared t .X8 256).ge = true ↔ s.stack ≠ [] := by
    rw [compared_ge,ptr,decide_eq_true_eq,show (256 : Word) = 256#64 by rfl,
      Store.ofNat_ge (x := 256) (y := 232+24*s.stack.length) (by decide) (by omega)]
    rw [ne_eq,← List.length_eq_zero_iff]
    omega
  rw [site.call,run,site.test]
  refine ⟨compared t .X8 256,?_,((fr.weaken (by decide)).trans (ft.weaken (by decide))).cmp,ptr⟩
  simp only [Bool.not_eq_true',Bool.eq_false_iff,cmp,ne_eq,Classical.not_not]

theorem drop (h : Status s p stop m) (cur : Cursor stop xs m)
    (stack : s.stack = f :: fs) (ptr : m.get .X8 = .ofNat 64 (base fs.length)) (pc : Int64) (gas : Nat) :
    ∃ t, exec (gas+5) pc%L.dropFrame (m.put .X30 pc.toUInt64.toBitVec) = exec gas pc t ∧
      Status {s with stack := fs} p stop t ∧ Cursor stop xs t ∧
      Cell s.work.lines t (base fs.length) f ∧ t.get .X8 = .ofNat 64 (base fs.length) := by
  have frames := h.active.frames
  rw [stack] at frames
  have room : fs.length < Spec.frameLimit := frames.fits
  let a := m.put .X30 pc.toUInt64.toBitVec
  have fr : Frame m a [.X30] := Frame.refl.put (by decide)
  obtain ⟨t,run,w⟩ := popSize ((fr.reg _ (by decide)).trans ptr) room gas
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]] at run
  have retain : Retains (f :: fs).length m t :=
    Retains.trans (Retains.same fr.mem) (Retains.write w frames.fits (.inr ⟨rfl,rfl⟩))
  have cells := retain.cells frames.cells
  cases cells with
  | cons head tail =>
    have newFrames : Represents s.work.lines fs t :=
      ⟨Nat.le_of_lt room,w.bytes (by simp),tail⟩
    have reg (q : XReg) (free : q ∉ [XReg.X0,.X27,.X30]) : t.get q = m.get q :=
      (w.reg q (by simp [sizeRegs] at free ⊢; exact ⟨free.1,free.2.1⟩)).trans (fr.reg q (by simp at free; simp [free]))
    refine ⟨t,run,retain.status h newFrames ?_ (fun _ => ⟨reg _ (by decide),reg _ (by decide)⟩),
      ⟨retain.buffer cur.toBuffer,(reg _ (by decide)).trans cur.ptr,(reg _ (by decide)).trans cur.val⟩,
      head,(reg _ (by decide)).trans ptr⟩
    intro q hq
    apply reg
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide

def subFrame : Spec.Frame → Bool
  | .sub _ => true
  | .loop _ => false

private theorem isSub {i : Nat} {ls : List Spec.Line} (cell : Cell ls m i f) :
    (CPU.widen (m.read (.ofNat 64 i)) == 0) = subFrame f := by
  cases cell with
  | sub tag _ => rw [(bytesAt.cons.mp tag).1]; rfl
  | loop ne slot _ _ =>
    rw [(bytesAt.cons.mp slot).1,subFrame,Bool.eq_false_iff,ne_eq,beq_iff_eq]
    exact mt (Scan.byte_eq (v := 0)).mp ne

theorem popSub (h : Status s p stop m) (cur : Cursor stop xs m)
    (stack : s.stack = f :: fs) (ptr : m.get .X8 = .ofNat 64 (base fs.length)) (gas : Nat) :
    ∃ t, exec (gas+10) pc%L.findSub_12 m =
      exec gas (if subFrame f then pc%L.findSub_32 else pc%L.findSub) t ∧
      Status {s with stack := fs} p stop t ∧ Cursor stop xs t ∧
      Cell s.work.lines t (base fs.length) f ∧ t.get .X8 = .ofNat 64 (base fs.length) := by
  obtain ⟨u,run,act,next,cell,pos⟩ := drop h cur stack ptr pc%L.findSub_16 (gas+4)
  change exec _ _ (m.put .X30 pc%L.findSub_16) = _ at run
  have room := act.active.frames.fits
  change fs.length ≤ Spec.frameLimit at room
  have fit : base fs.length < 65536 := by unfold Spec.frameLimit at room; unfold base; omega
  rw [more (step%L.findSub_12 _),run]
  execute_pc L.findSub_16 .. L.findSub_28
  simp only [compared_eq,get_put,ite_true,pos,small_mask fit,read_put,isSub cell]
  let t := compared ((u.put .X27 (.ofNat 64 (base fs.length))).put .X0
    (CPU.widen (u.read (.ofNat 64 (base fs.length))))) .X0 0
  have fr : Frame u t [.X27,.X0] := by unfold t; keep_registers
  have cell' : Cell s.work.lines t (base fs.length) f := by
    have keep : Keep u t (base fs.length+24) := fun buf _ => buf.same fr.mem
    cases cell with
    | sub tag saved => exact .sub (tag.same fr.mem) (keep.saved saved (Nat.le_add_right _ _))
    | loop ne slot saved data =>
      exact .loop ne (slot.same fr.mem) (keep.saved saved (Nat.le_add_right _ _)) (keep.counter data (Nat.le_add_right _ _))
  refine ⟨t,?_,act.keep fr,next.keep fr,cell',(fr.reg _ (by decide)).trans pos⟩
  cases f <;> rfl

end GWBasic.Proofs.Interactive.Entry.Flow.Stack
