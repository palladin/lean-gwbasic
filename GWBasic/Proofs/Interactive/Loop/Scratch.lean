import GWBasic.Proofs.Interactive.Loop.Store
import GWBasic.Proofs.Interactive.Control.FrameMemory

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Value NumericType)
open Packed Arithmetic
open Stack (base Retains)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {stop : Nat} {xs : Code} {v : Value}
  {i : Nat} {kind : NumericType} {rs : List XReg} {fs : List Spec.Frame} {a d : Nat}
  {bs : List UInt8}

abbrev At (m : CPU.State) (i : Nat) (v : Value) := bytesAt m i (valueBytes (storageValue v))

theorem span (v : Value) : (valueBytes (storageValue v)).length = bytes v.kind := by
  rw [Packed.size,storageValue_kind]

theorem narrowBytes (non : kind ≠ .double) : bytes kind ≤ 4 := by
  cases kind <;> first | decide | contradiction

theorem room (fit : d < Spec.frameLimit) : base d+24 ≤ 496 := by
  unfold base; unfold Spec.frameLimit at fit; omega

abbrev storeRegs : List XReg := .X30 :: clobbered

theorem writeAt (pos : m.get .X19 = .ofNat 64 i) (val : Holds m v)
    (fit : i+bytes v.kind ≤ 65536) (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+80) pc%L.writePacked (m.put .X30 pc.toUInt64.toBitVec) =
      exec g pc t ∧ Writes m t i (valueBytes (storageValue v)) storeRegs := by
  let a := m.put .X30 pc.toUInt64.toBitVec
  have link : Frame m a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g,t,left,w,_,run⟩ := writeValue (val.frame link) ((link.reg _ (by decide)).trans pos) fit gas
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]] at run
  exact ⟨g,t,left,run,(w.weaken (by decide)).before (link.weaken (by decide))⟩

theorem available {ls} (stack : Stack.Represents ls fs m) (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) pc%L.availableFrame (m.put .X30 pc.toUInt64.toBitVec) =
      exec g (if fs.length ≥ Spec.frameLimit then pc%L.memoryError else pc) t ∧
      Frame m t (.X30 :: Stack.accessRegs) ∧
      (fs.length < Spec.frameLimit → t.get .X8 = .ofNat 64 (base fs.length)) := by
  let a := m.put .X30 pc.toUInt64.toBitVec
  have link : Frame m a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g,t,left,run,ft,ptr⟩ := Stack.available (stack.same link.mem) gas
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]] at run
  exact ⟨g,t,left,run,(link.weaken (by decide)).trans (ft.weaken (by decide)),ptr⟩

def Free (d a len : Nat) :=
  (base d ≤ a ∧ a+len ≤ 496) ∨ (880 ≤ a ∧ a+len ≤ 1024)

theorem scratch (h : Status s p stop m d) (cur : Cursor stop xs m)
    (w : Writes m t a bs rs) (free : Free s.stack.length a bs.length)
    (keep : ∀ q ∈ live ++ [.X10,.X1,.X4], q ∉ rs := by decide) :
    Status s p stop t d ∧ Cursor stop xs t := by
  have lim := h.active.frames.fits
  unfold Spec.frameLimit at lim
  unfold Free base at free
  have retain : Retains s.stack.length m t := by
    intro i data mem whereAt
    unfold base at whereAt
    exact w.preserve (by omega) mem (by omega) (by omega)
  have st : Stack.Represents s.work.lines s.stack t d :=
    ⟨h.active.frames.fits,w.preserve (by omega) h.active.frames.size (by simp) (by simp; omega),
     retain.cells h.active.frames.cells⟩
  refine ⟨retain.status h st ?_ (fun _ => ⟨w.reg _ (keep _ (by decide)),w.reg _ (keep _ (by decide))⟩),
    retain.buffer cur.toBuffer,(w.reg _ (keep _ (by decide))).trans cur.ptr,
    (w.reg _ (keep _ (by decide))).trans cur.val⟩
  intro r hr
  apply w.reg
  apply keep
  simp [live,stateRegs] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl <;> simp

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
