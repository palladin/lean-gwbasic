import GWBasic.Proofs.Interactive.Control.FrameMemory
import GWBasic.Proofs.Interactive.Control.SkipToken

namespace GWBasic.Proofs.Interactive.Entry.Flow.Stack

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {m : CPU.State} {n : Nat}

both_images

verify_pc L.restoreFrame .. L.restoreFrame_100

variable {i row line : Nat} {loc : Option Nat}

abbrev readFrameRegs : List XReg := [.X1,.X4,.X10,.X12,.X20,.X21,.X24,.X27]

private theorem join (h : n < 65536) :
    CPU.widen n.toUInt8 + (CPU.widen (n/256).toUInt8 <<< 8) = .ofNat 64 n := by
  simpa only [Nat.shiftRight_eq_div_pow] using (Store.header (n := n) (by omega))

private theorem readCursor (ptr : m.get .X8 = .ofNat 64 i) (room : i+7 < 65536)
    (small : n < 65536) (buf : bytesAt m (i+2) (word n)) (gas : Nat) :
    ∃ t, exec (gas+7) pc%L.restoreFrame m = exec gas pc%L.restoreFrame_28 t ∧
      Frame m t [.X4,.X20,.X21,.X27] ∧ t.get .X4 = .ofNat 64 n := by
  obtain ⟨lo,tail⟩ := bytesAt.cons.mp buf
  have hi := (bytesAt.cons.mp tail).1
  frame_pc L.restoreFrame .. L.restoreFrame_24
  refine ⟨_,rfl,?_,?_⟩
  · keep_registers
  simp only [get_put,read_put,ite_true,reduceCtorEq,ite_false,ptr,
    show (2 : Word) = 2#64 by rfl,show (3 : Word) = 3#64 by rfl,← BitVec.ofNat_add,
    small_mask (by omega : i+2 < 65536),small_mask (by omega : i+3 < 65536),lo,hi,join small]

private theorem readRecord (ptr : m.get .X8 = .ofNat 64 i) (room : i+7 < 65536)
    (small : n < 65536) (buf : bytesAt m (i+4) (word n)) (gas : Nat) :
    ∃ t, exec (gas+7) pc%L.restoreFrame_28 m = exec gas pc%L.restoreFrame_56 t ∧
      Frame m t [.X10,.X20,.X21,.X27] ∧ t.get .X10 = .ofNat 64 n := by
  obtain ⟨lo,tail⟩ := bytesAt.cons.mp buf
  have hi := (bytesAt.cons.mp tail).1
  frame_pc L.restoreFrame_28 .. L.restoreFrame_52
  refine ⟨_,rfl,?_,?_⟩
  · keep_registers
  simp only [get_put,read_put,ite_true,reduceCtorEq,ite_false,ptr,
    show (4 : Word) = 4#64 by rfl,show (5 : Word) = 5#64 by rfl,← BitVec.ofNat_add,
    small_mask (by omega : i+4 < 65536),small_mask (by omega : i+5 < 65536),lo,hi,join small]

private theorem readLine (ptr : m.get .X8 = .ofNat 64 i) (room : i+7 < 65536)
    (small : n < 65536) (buf : bytesAt m (i+6) (word n)) (gas : Nat) :
    ∃ t, exec (gas+7) pc%L.restoreFrame_56 m = exec gas pc%L.restoreFrame_84 t ∧
      Frame m t [.X12,.X20,.X21,.X27] ∧ t.get .X12 = .ofNat 64 n := by
  obtain ⟨lo,tail⟩ := bytesAt.cons.mp buf
  have hi := (bytesAt.cons.mp tail).1
  frame_pc L.restoreFrame_56 .. L.restoreFrame_80
  refine ⟨_,rfl,?_,?_⟩
  · keep_registers
  simp only [get_put,read_put,ite_true,reduceCtorEq,ite_false,ptr,
    show (6 : Word) = 6#64 by rfl,show (7 : Word) = 7#64 by rfl,← BitVec.ofNat_add,
    small_mask (by omega : i+6 < 65536),small_mask (by omega : i+7 < 65536),lo,hi,join small]

/-- Three little-endian 16-bit words. The saved row is zero exactly
when this continuation belongs to the direct command buffer. -/
theorem readFrame (ptr : m.get .X8 = .ofNat 64 i) (room : i+7 < 65536)
    (small : n < 65536) (sr : row < 65536) (sl : line < 65536)
    (buf : bytesAt m (i+2) (savedBytes n row line)) (gas : Nat) :
    ∃ t, exec (gas+21) pc%L.restoreFrame m = exec gas pc%L.restoreFrame_84 t ∧
      Frame m t readFrameRegs ∧ t.get .X4 = .ofNat 64 n ∧
      t.get .X10 = .ofNat 64 row ∧ t.get .X12 = .ofNat 64 line := by
  obtain ⟨pair,c⟩ := bytesAt.append.mp buf
  obtain ⟨a,b⟩ := bytesAt.append.mp pair
  obtain ⟨u,first,fu,pos⟩ := readCursor ptr room small a (gas+14)
  obtain ⟨w,second,fw,recAddr⟩ :=
    readRecord ((fu.reg _ (by decide)).trans ptr) room sr (b.same fu.mem) (gas+7)
  obtain ⟨t,third,ft,num⟩ :=
    readLine ((fw.reg _ (by decide)).trans ((fu.reg _ (by decide)).trans ptr)) room sl
      (c.same (fw.mem.trans fu.mem)) gas
  refine ⟨t,first.trans (second.trans third),?_,?_,(ft.reg _ (by decide)).trans recAddr,num⟩
  · exact ((fu.weaken (by decide)).trans (fw.weaken (by decide))).trans (ft.weaken (by decide))
  exact (ft.reg _ (by decide)).trans ((fw.reg _ (by decide)).trans pos)

theorem restoreMode (val : m.get .X10 = .ofNat 64 row) (small : row < 65536)
    (zero : row = 0 ↔ loc = none) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.restoreFrame_84 m = exec g pc%L.readToken t ∧
      Frame m t [.X24] ∧ t.get .X24 = mode loc := by
  frame_pc L.restoreFrame_84 .. L.restoreFrame_92
  cases loc with
  | none =>
    rw [ite_eq_left (by simp [compared_eq,get_put,val,zero.mpr rfl])]
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    simp [get_compared,get_put,mode]
  | some l =>
    have ne : BitVec.ofNat 64 row ≠ 0 := by
      have nz : row ≠ 0 := mt zero.mp (by simp)
      rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact nz
    rw [ite_eq_right (by simp [compared_eq,get_put,val]; exact ne)]
    frame_pc L.restoreFrame_96 .. L.restoreFrame_100
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    simp [get_put,mode]

end_images

end GWBasic.Proofs.Interactive.Entry.Flow.Stack
