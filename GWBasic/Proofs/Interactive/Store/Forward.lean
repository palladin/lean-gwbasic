import GWBasic.Proofs.Interactive.Store.Find
import GWBasic.Proofs.Interactive.Store.Region

/-! The two forward copies in editProgram move a suffix to the left
or copy the staged body and terminator to the new record. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

both_images

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc L.shiftLeft .. L.moreLeft_8
verify_pc L.copyRecord .. L.moreRecord_4

abbrev forwardRegs (dest : XReg) : List XReg := [.X2, dest, .X20, .X27]

structure Forward (pc : Int64) (dest stop : XReg) : Prop where
  fixed : stop ∉ forwardRegs dest
  check : ∀ gas s, exec (gas+2) (pc+24) s =
    exec gas (if !decide (s.get stop ≤ s.get .X2) then pc else pc+32)
      (compared s .X2 (s.get stop))
  one : ∀ {i a : Nat} {s : CPU.State} {b : UInt8} (gas : Nat),
    i < 65536 → a < 65536 → s.get .X2 = .ofNat 64 i → s.get dest = .ofNat 64 a →
    s.read (.ofNat 64 i) = b →
    ∃ t, exec (gas+6) pc s = exec gas (pc+24) t ∧ Writes s t a [b] (forwardRegs dest) ∧
      t.get .X2 = .ofNat 64 (i+1) ∧ t.get dest = .ofNat 64 (a+1)

theorem shiftLeft : Forward pc%L.shiftLeft .X15 .X11 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro gas s; change exec (gas+2) pc%L.moreLeft s = _; store_pc L.moreLeft .. L.moreLeft_4; rw [BitVec.shiftLeft_zero]; rfl
  · intro i a s b gas hi ha src dest byte
    store_pc L.shiftLeft .. L.shiftLeft_20
    simp [get_put, read_put, src, dest, byte, small_mask hi, small_mask ha, byte_widen, get_write]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · refine Writes.after (Writes.before (Writes.byte (s :=
        ((s.put .X27 (.ofNat 64 i)).put .X20 (CPU.widen b)).put .X27 (.ofNat 64 a)) b) ?_) ?_
      all_goals keep_registers
    all_goals simp [get_put, BitVec.ofNat_add]

theorem copyRecord : Forward pc%L.copyRecord .X10 .X3 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro gas s; change exec (gas+2) pc%L.moreRecord s = _; store_pc L.moreRecord .. L.moreRecord_4; rw [BitVec.shiftLeft_zero]; rfl
  · intro i a s b gas hi ha src dest byte
    store_pc L.copyRecord .. L.copyRecord_20
    simp [get_put, read_put, src, dest, byte, small_mask hi, small_mask ha, byte_widen, get_write]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · refine Writes.after (Writes.before (Writes.byte (s :=
        ((s.put .X27 (.ofNat 64 i)).put .X20 (CPU.widen b)).put .X27 (.ofNat 64 a)) b) ?_) ?_
      all_goals keep_registers
    all_goals simp [get_put, BitVec.ofNat_add]

theorem Forward.run {pc dest stop} (loop : Forward pc dest stop)
    {i a : Nat} {s : CPU.State} {bs : List UInt8} (gas : Nat)
    (left : a ≤ i) (fits : i + bs.length ≤ 65536) (src : s.get .X2 = .ofNat 64 i)
    (dst : s.get dest = .ofNat 64 a) (limit : s.get stop = .ofNat 64 (i+bs.length))
    (buf : bytesAt s i bs) :
    ∃ t, exec (gas+2+8*bs.length) (pc+24) s = exec gas (pc+32) t ∧
      Writes s t a bs (forwardRegs dest) := by
  induction bs generalizing i a s with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at limit ⊢
    rw [loop.check, ite_eq_right (by simp [limit, src])]
    exact ⟨_, rfl, Writes.nil Frame.refl.cmp⟩
  | cons b bs ih =>
    rw [List.length_cons] at limit fits ⊢
    have test : (!decide (s.get stop ≤ s.get .X2)) = true := by
      rw [limit, src, Bool.not_eq_true', decide_eq_false_iff_not,
        ofNat_ge (by omega) (by omega)]
      omega
    let u := compared s .X2 (s.get stop)
    obtain ⟨head, tail⟩ := bytesAt.cons.mp buf
    obtain ⟨v, copy, w, next, out⟩ := loop.one (s := u) (gas+2+8*bs.length)
      (by omega : i < 65536) (by omega : a < 65536) src dst head
    have step : Writes s v a [b] (forwardRegs dest) := w.before Frame.refl.cmp
    obtain ⟨t, run, writes⟩ := ih (by omega) (by omega) next out
      (by rw [step.reg _ loop.fixed, limit]; congr 1; omega)
      (step.preserve (by simp; omega) tail (by omega) (by simp; omega))
    rw [Nat.mul_succ, ← Nat.add_assoc, loop.check, ite_eq_left test]
    exact ⟨t, copy.trans run, step.join writes⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Store
