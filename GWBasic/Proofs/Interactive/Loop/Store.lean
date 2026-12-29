import GWBasic.Proofs.Interactive.Loop.Increment

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value NumericType Counter)
open Packed Arithmetic
open Stack (base Parameters)
open Assignment (name)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {stop : Nat} {xs : Code} {v : Value}
  {c : Counter} {i : Nat} {j : Fin 26} {kind : NumericType} {fs : List Spec.Frame}

def update (s : Spec.State) (c : Counter) (v : Value) := Spec.store s c.name v

theorem readUpdate (s : Spec.State) (c : Counter) (v : Value) :
    counterValue (update s c v) c = v := by
  simp [counterValue, update, Spec.store, Spec.Values.write, Spec.Values.read]

theorem topRoom {loc} (h : Active s loc m) (stack : s.stack = .loop c :: fs) :
    base fs.length + 24 ≤ 496 := by
  have fit := h.frames.fits
  rw [stack,List.length_cons] at fit
  unfold base
  unfold Spec.frameLimit at fit
  omega

theorem saved {loc} (h : Active s loc m) (stack : s.stack = .loop c :: fs) :
    Stack.Saved s.work.lines c.resume m (base fs.length) := by
  have cells := h.frames.cells
  rw [stack] at cells
  cases cells with
  | cons head _ =>
    cases head with
    | loop _ _ save _ => exact save

theorem parametersWrite (h : Parameters c m i j kind) (low : i+24 ≤ 496)
    (write : Assignment.Write m t j kind v) (typed : v.kind = kind) : Parameters c t i j kind := by
  have le : slot j kind + (valueBytes (storageValue v)).length ≤ 1024 := by
    rw [Packed.size,storageValue_kind,typed]; exact Assignment.slotBound _ _
  have ok : 512 ≤ slot j kind := by cases kind <;> simp [slot] <;> omega
  have hold : ∀ {i bs}, bytesAt m i bs → i+bs.length ≤ 496 → bytesAt t i bs :=
    fun mem hi => write.preserve (by omega) mem (by omega) (.inl (by omega))
  refine ⟨h.name,h.narrow,h.boundKind,h.stepKind,hold h.width (by simp; omega),
    hold h.bound ?_,hold h.sign (by simp; omega),hold h.stride ?_⟩
  · rw [Packed.size,storageValue_kind]; have := Packed.size_le c.bound.kind; omega
  rw [Packed.size,storageValue_kind]; have := Packed.size_le c.stride.kind; omega

theorem storeCounter (h : Status s p stop m) (cur : Cursor stop xs m)
    (params : Parameters c m i j kind) (low : i+24 ≤ 496)
    (pos : m.get .X19 = .ofNat 64 (slot j kind)) (val : Holds m v)
    (typed : v.kind = kind) (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+80) pc%L.writePacked (m.put .X30 pc.toUInt64.toBitVec) =
      exec g pc t ∧ Status (update s c v) p stop t ∧ Cursor stop xs t ∧
      Parameters c t i j kind ∧ t.get .X2 = m.get .X2 ∧
      t.get .X8 = m.get .X8 ∧ t.get .X15 = width kind := by
  let a := m.put .X30 pc.toUInt64.toBitVec
  have link : Frame m a [.X30] := Frame.refl.put (by decide)
  have length := Assignment.slotBound j kind
  obtain ⟨g,t,left,w,_,run⟩ := writeValue (val.frame link) ((link.reg _ (by decide)).trans pos)
    (by rw [typed]; omega) gas
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]] at run
  have write : Assignment.Write m t j kind v := (w.weaken (by decide)).before (link.weaken (by decide))
  have eq : v.coerceTo kind = .ok v := by rw [← typed]; cases v <;> rfl
  obtain ⟨ctx, next⟩ := Assignment.preserve h cur
    (by rw [eq]; rfl : outcome (v.coerceTo kind) = some v) write
  rw [← show c.name = name j kind from params.name] at ctx
  exact ⟨g,t,left,run,ctx,next,parametersWrite params low write typed,write.reg _ (by decide),
    write.reg _ (by decide),by rw [write.reg _ (by decide),val.width_eq,typed]⟩

theorem topCall {loc} (h : Active s loc m) (stack : s.stack = .loop c :: fs)
    (pc : Int64) (gas : Nat) :
    ∃ t, exec (gas+5) pc%L.topFrame (m.put .X30 pc.toUInt64.toBitVec) = exec gas pc t ∧
      Frame m t (.X30 :: Stack.accessRegs) ∧ t.get .X8 = .ofNat 64 (base fs.length) := by
  let a := m.put .X30 pc.toUInt64.toBitVec
  have link : Frame m a [.X30] := Frame.refl.put (by decide)
  obtain ⟨t,run,ft,ptr⟩ := Stack.top (h.frames.same link.mem) gas
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]] at run
  rw [stack,List.length_cons,show 232+24*(fs.length+1) = base fs.length by unfold base; omega] at ptr
  exact ⟨t,run,(link.weaken (by decide)).trans (ft.weaken (by decide)),ptr⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
