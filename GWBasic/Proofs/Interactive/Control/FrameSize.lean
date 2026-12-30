import GWBasic.Proofs.Interactive.Control.FrameRegion

namespace GWBasic.Proofs.Interactive.Entry.Flow.Stack

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {m : CPU.State} {n : Nat}

abbrev accessRegs : List XReg := [.X0,.X8,.X27]
abbrev sizeRegs : List XReg := [.X0,.X27]

variable {fs : List Spec.Frame} {ls : List Spec.Line}

theorem widened (le : n ≤ Spec.frameLimit) :
    CPU.widen (count n) = .ofNat 64 (24*n) := by
  unfold Spec.frameLimit at le
  rw [← BitVec.toNat_inj,Reader.wide,BitVec.toNat_ofNat]
  change (24*n)%256 = (24*n)%2^64
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem countValue (h : Represents ls fs m) :
    CPU.widen (m.read 877) = .ofNat 64 (24*fs.length) := by
  rw [show m.read 877 = count fs.length from h.size 0 (by simp),widened h.fits]

both_images

verify_pc L.availableFrame .. L.pushFrame_12

/-- A new frame starts at 256 plus the byte count in use. The tenth
frame ends at 496. A full stack transfers to the memory error handler. -/
theorem checkRoom (fits : n ≤ Spec.frameLimit)
    (value : CPU.widen (m.read 877) = .ofNat 64 (24*n)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) pc%L.availableFrame m =
      exec g (if n ≥ Spec.frameLimit then pc%L.memoryError else CPU.returnPC m .X30) t ∧
      Frame m t accessRegs ∧
      (n < Spec.frameLimit → t.get .X8 = .ofNat 64 (base n)) := by
  unfold Spec.frameLimit at fits
  frame_pc L.availableFrame .. L.availableFrame_16
  simp only [get_put,ite_true,show mask 877 = 877 from rfl,read_put,value]
  have test : decide ((240 : Word) ≤ .ofNat 64 (24*n)) = true ↔ n ≥ Spec.frameLimit := by
    rw [decide_eq_true_eq,show (240 : Word) = 240#64 by rfl,Store.ofNat_ge (x := 240) (y := 24*n) (by decide) (by omega)]
    unfold Spec.frameLimit; omega
  by_cases full : n ≥ Spec.frameLimit
  · rw [ite_eq_left (by simp only [compared_ge,get_put,ite_true]; exact test.mpr full),ite_eq_left full]
    refine ⟨_,_,by omega,rfl,?_,fun lt => False.elim (Nat.not_lt.mpr full lt)⟩
    keep_registers
  rw [ite_eq_right (by simp only [compared_ge,get_put,ite_true]; exact mt test.mp full),ite_eq_right full]
  frame_pc L.availableFrame_20 .. L.availableFrame_24
  simp only [get_compared,get_put,ite_true,CPU.returnPC,reduceCtorEq,ite_false]
  refine ⟨_,_,by omega,rfl,?_,?_⟩
  · keep_registers
  intro _
  simp [get_put,base,BitVec.ofNat_add,BitVec.add_comm]

theorem readSize (value : CPU.widen (m.read 877) = .ofNat 64 (24*n)) (gas : Nat) :
    ∃ t, exec (gas+5) pc%L.topFrame m = exec gas (CPU.returnPC m .X30) t ∧
      Frame m t accessRegs ∧ t.get .X8 = .ofNat 64 (232+24*n) := by
  frame_pc L.topFrame .. L.topFrame_16
  simp only [get_put,ite_true,show mask 877 = 877 from rfl,read_put,value,CPU.returnPC,
    reduceCtorEq,ite_false]
  refine ⟨_,rfl,?_,?_⟩
  · keep_registers
  simp [get_put,BitVec.ofNat_add,BitVec.add_comm]

theorem popSize (addr : m.get .X8 = .ofNat 64 (base n)) (le : n < Spec.frameLimit) (gas : Nat) :
    ∃ t, exec (gas+5) pc%L.dropFrame m = exec gas (CPU.returnPC m .X30) t ∧
      Writes m t 877 [count n] sizeRegs := by
  have byte : CPU.byte (m.get .X8 - 256) = count n := by
    unfold Spec.frameLimit at le
    rw [addr,base,Nat.add_comm,BitVec.ofNat_add,show (256 : Word) = 256#64 by rfl,BitVec.add_sub_cancel]
    exact Store.lowByte (by omega)
  frame_pc L.dropFrame .. L.dropFrame_16
  simp only [get_put,ite_true,ite_false,reduceCtorEq,show mask 877 = 877 from rfl,byte,
    CPU.returnPC,get_write]
  refine ⟨_,rfl,?_⟩
  apply Writes.before (Writes.byte _)
  keep_registers

theorem pushSize (addr : m.get .X8 = .ofNat 64 (base n)) (le : n < Spec.frameLimit) (gas : Nat) :
    ∃ t, exec (gas+4) pc%L.pushFrame m = exec gas pc%L.saveCursor t ∧
      Writes m t 877 [count (n+1)] sizeRegs := by
  have byte : CPU.byte (m.get .X8 - 232) = count (n+1) := by
    unfold Spec.frameLimit at le
    rw [addr,show base n = 24*(n+1)+232 by unfold base; omega,BitVec.ofNat_add,show (232 : Word) = 232#64 by rfl,
      BitVec.add_sub_cancel]
    exact Store.lowByte (by omega)
  frame_pc L.pushFrame .. L.pushFrame_12
  simp only [get_put,ite_true,ite_false,reduceCtorEq,show mask 877 = 877 from rfl,byte]
  refine ⟨_,rfl,?_⟩
  apply Writes.before (Writes.byte _)
  keep_registers

end_images

/-- A new frame starts at 256 plus the byte count in use. The tenth
frame ends at 496. A full stack transfers to the memory error handler. -/
theorem available (h : Represents ls fs m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) pc%L.availableFrame m =
      exec g (if fs.length ≥ Spec.frameLimit then pc%L.memoryError else CPU.returnPC m .X30) t ∧
      Frame m t accessRegs ∧
      (fs.length < Spec.frameLimit → t.get .X8 = .ofNat 64 (base fs.length)) :=
  checkRoom h.fits (countValue h) gas

theorem top (h : Represents ls fs m) (gas : Nat) :
    ∃ t, exec (gas+5) pc%L.topFrame m = exec gas (CPU.returnPC m .X30) t ∧
      Frame m t accessRegs ∧ t.get .X8 = .ofNat 64 (232+24*fs.length) :=
  readSize (countValue h) gas

end GWBasic.Proofs.Interactive.Entry.Flow.Stack
