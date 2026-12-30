import GWBasic.Proofs.Interactive.Control.State
import GWBasic.Proofs.Interactive.Control.FrameSize

namespace GWBasic.Proofs.Interactive.Entry.Flow.Stack

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {p : Spec.Cursor} {m : CPU.State} {n : Nat}

both_images

verify_pc L.saveCursor .. L.pushStored_56

abbrev storeRegs : List XReg := [.X20,.X21,.X27]
abbrev saveRegs : List XReg := [.X10,.X12,.X20,.X21,.X22,.X27]

private def putByte (m : CPU.State) (index : Word) (b : UInt8) :=
  ((m.put .X20 index).put .X27 (mask index)).write (mask index) b

private def putWord (m : CPU.State) (off : Nat) (r : XReg) :=
  let v := m.get r
  let high := v / m.get .X22
  let t := putByte m (m.get .X8 + .ofNat 64 off) (CPU.byte v)
  putByte (t.put .X21 high) (m.get .X8 + .ofNat 64 (off+1)) (CPU.byte high)

private theorem byteWrite {a : Nat} (small : a < 65536) (b : UInt8) :
    Writes m (putByte m (.ofNat 64 a) b) a [b] storeRegs := by
  unfold putByte
  rw [small_mask small]
  apply Writes.before (Writes.byte _)
  keep_registers

private theorem wordWrite {a off : Nat} {r : XReg} (ptr : m.get .X8 = .ofNat 64 a)
    (divider : m.get .X22 = 256) (val : m.get r = .ofNat 64 n) (small : n < 65536)
    (room : a + off + 1 < 65536) :
    Writes m (putWord m off r) (a+off) (word n) storeRegs := by
  unfold putWord
  simp only [ptr,val,divider,← BitVec.ofNat_add,← Nat.add_assoc,Store.lowByte (by omega : n < 2^64)]
  rw [show (256 : Word) = 256#64 by rfl,Store.highByte (by omega),Nat.shiftRight_eq_div_pow]
  have first := byteWrite (m := m) (a := a+off) (by omega) n.toUInt8
  exact first.join ((byteWrite room (n/256).toUInt8).before (Frame.refl.put (by decide)))

private theorem savePointer (gas : Nat) (m : CPU.State) :
    exec (gas+7) pc%L.saveCursor_4 m = exec gas pc%L.saveCursor_32 (putWord m 2 .X4) := by
  frame_pc L.saveCursor_4 .. L.saveCursor_28
  simp only [get_put,ite_true,reduceCtorEq,ite_false,get_write]
  rfl

private theorem saveRecord (gas : Nat) (m : CPU.State) :
    exec (gas+7) pc%L.pushStored m = exec gas pc%L.pushStored_28 (putWord m 4 .X10) := by
  frame_pc L.pushStored .. L.pushStored_24
  simp only [get_put,ite_true,reduceCtorEq,ite_false,get_write]
  rfl

private theorem saveLine (gas : Nat) (m : CPU.State) :
    exec (gas+7) pc%L.pushStored_28 m = exec gas pc%L.pushStored_56 (putWord m 6 .X12) := by
  frame_pc L.pushStored_28 .. L.pushStored_52
  simp only [get_put,ite_true,reduceCtorEq,ite_false,get_write]
  rfl

variable {i row line : Nat}

private theorem stored (ptr : m.get .X8 = .ofNat 64 i) (room : i+7 < 65536)
    (divider : m.get .X22 = 256) (record : m.get .X10 = .ofNat 64 row)
    (number : m.get .X12 = .ofNat 64 line) (sr : row < 65536) (sl : line < 65536) (gas : Nat) :
    ∃ t, exec (gas+15) pc%L.pushStored m = exec gas (CPU.returnPC m .X30) t ∧
      Writes m t (i+4) (word row ++ word line) storeRegs := by
  have wr := wordWrite ptr divider record sr (by omega : i+4+1 < 65536)
  have last := wordWrite ((wr.reg _ (by decide)).trans ptr)
    ((wr.reg _ (by decide)).trans divider) ((wr.reg _ (by decide)).trans number) sl room
  have both := wr.join last
  rw [saveRecord (gas+8),saveLine (gas+1),more (step%L.pushStored_56 _),both.ret]
  exact ⟨_,rfl,both⟩

private theorem origin (ptr : m.get .X8 = .ofNat 64 i) (room : i+7 < 65536)
    (divider : m.get .X22 = 256) (direct : m.get .X24 = mode p.line)
    (record : m.get .X10 = .ofNat 64 row ∨ p.line = none ∧ row = 0)
    (number : ∀ l, p.line = some l → m.get .X12 = .ofNat 64 l)
    (sr : row < 65536) (sl : p.line.getD 0 < 65536)
    (noLine : p.line = Option.none → row = 0) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+19) pc%L.saveCursor_32 m = exec g (CPU.returnPC m .X30) t ∧
      Writes m t (i+4) (word row ++ word (p.line.getD 0)) saveRegs ∧
      (p.line ≠ none → t.get .X10 = m.get .X10 ∧ t.get .X12 = m.get .X12) := by
  frame_pc L.saveCursor_32 .. L.saveCursor_36
  let a := compared m .X24 0
  cases eq : p.line with
  | none =>
    have zero := noLine eq
    subst row
    rw [ite_eq_right (by simp [compared_eq,direct,eq,mode])]
    frame_pc L.saveCursor_40 .. L.saveCursor_44
    let b := (a.put .X10 0).put .X12 0
    have fr : Frame m b [.X10,.X12] := by unfold b a; keep_registers
    obtain ⟨t,run,wr⟩ := stored (m := b) ((fr.reg _ (by decide)).trans ptr) room
      ((fr.reg _ (by decide)).trans divider) (row := 0) (line := 0)
      (by simp [b,get_put]) (by simp [b,get_put]) (by decide) (by decide) gas
    rw [fr.ret] at run
    exact ⟨gas,t,Nat.le_refl _,run,(wr.weaken (by decide)).before (fr.weaken (by decide)),by simp⟩
  | some l =>
    rw [ite_eq_left (by simp [compared_eq,direct,eq,mode])]
    have fr : Frame m a saveRegs := Frame.refl.cmp
    have recAddr := record.resolve_right (by simp [eq])
    obtain ⟨t,run,wr⟩ := stored (m := a) ptr room divider recAddr (number l eq) sr
      (by simpa [eq] using sl) (gas+2)
    exact ⟨gas+2,t,by omega,run,(wr.weaken (by decide)).before fr,
      fun _ => ⟨wr.reg _ (by decide),wr.reg _ (by decide)⟩⟩

theorem saveCursor (ptr : m.get .X8 = .ofNat 64 i) (room : i+7 < 65536)
    (pos : m.get .X4 = .ofNat 64 n) (small : n < 65536) (direct : m.get .X24 = mode p.line)
    (record : m.get .X10 = .ofNat 64 row ∨ p.line = none ∧ row = 0)
    (number : ∀ l, p.line = some l → m.get .X12 = .ofNat 64 l)
    (sr : row < 65536) (sl : p.line.getD 0 < 65536)
    (noLine : p.line = Option.none → row = 0) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+27) pc%L.saveCursor m = exec g (CPU.returnPC m .X30) t ∧
      Writes m t (i+2) (savedBytes n row (p.line.getD 0)) saveRegs ∧
      (p.line ≠ none → t.get .X10 = m.get .X10 ∧ t.get .X12 = m.get .X12) := by
  let a := m.put .X22 256
  have fa : Frame m a [.X22] := Frame.refl.put (by decide)
  have by256 : a.get .X22 = 256 := by simp [a,get_put]
  have first := wordWrite ((fa.reg _ (by decide)).trans ptr) by256 ((fa.reg _ (by decide)).trans pos)
    small (by omega : i+2+1 < 65536)
  have w := (first.weaken (by decide : storeRegs ⊆ .X22 :: storeRegs)).before (fa.weaken (by decide))
  obtain ⟨g,t,left,run,wr,kept⟩ := origin ((w.reg _ (by decide)).trans ptr) room
    ((first.reg _ (by decide)).trans by256) ((w.reg _ (by decide)).trans direct)
    (record.imp_left ((w.reg _ (by decide)).trans ·))
    (fun l eq => (w.reg _ (by decide)).trans (number l eq)) sr sl noLine gas
  rw [w.ret] at run
  rw [more (step%L.saveCursor _), savePointer (gas+19)]
  exact ⟨g,t,left,run,by
    unfold savedBytes; rw [List.append_assoc]; exact (w.weaken (by decide)).join wr,
    fun st => ⟨(kept st).1.trans (w.reg _ (by decide)),(kept st).2.trans (w.reg _ (by decide))⟩⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Flow.Stack
