import GWBasic.Proofs.Interactive.Store.Forward

/-! When a record grows, the interpreter starts at the end of the
listing. Each store falls strictly above the unread source bytes. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

both_images

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc L.shiftRight .. L.moreRight_4

abbrev backRegs : List XReg := [.X11, .X19, .X20, .X27]

variable {i a : Nat} {s : CPU.State} {bs : List UInt8} {b : UInt8}

private theorem backByte (gas : Nat) (hi : i < 65536) (ha : a < 65536)
    (src : s.get .X11 = .ofNat 64 (i+1)) (dst : s.get .X19 = .ofNat 64 (a+1))
    (byte : s.read (.ofNat 64 i) = b) :
    ∃ t, exec (gas+6) pc%L.moveBack s = exec gas pc%L.moreRight t ∧ Writes s t a [b] backRegs ∧
      t.get .X11 = .ofNat 64 i ∧ t.get .X19 = .ofNat 64 a := by
  have pred (n : Nat) : BitVec.ofNat 64 (n+1) - 1#64 = .ofNat 64 n := by
    rw [BitVec.ofNat_add]
    generalize BitVec.ofNat 64 n = v
    bv_decide
  store_pc L.moveBack .. L.moveBack_20
  simp [get_put, read_put, src, dst, byte, small_mask hi, small_mask ha, byte_widen, pred]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · refine Writes.before (Writes.byte _) ?_
    keep_registers
  all_goals simp [get_put, get_write]

theorem shiftRight (gas : Nat) (right : i ≤ a) (fits : a + bs.length ≤ 65536)
    (src : s.get .X11 = .ofNat 64 (i+bs.length))
    (dst : s.get .X19 = .ofNat 64 (a+bs.length)) (begin : s.get .X2 = .ofNat 64 i)
    (buf : bytesAt s i bs) :
    ∃ t, exec (gas+2+8*bs.length) pc%L.moreRight s = exec gas pc%L.writeRecord t ∧
      Writes s t a bs backRegs := by
  induction bs using (measure (@List.length UInt8)).wf.induction generalizing s with
  | h bs ih =>
    rw [show gas+2+8*bs.length = gas+8*bs.length+2 by omega, more (step%L.moreRight _), BitVec.shiftLeft_zero, more (step%L.moreRight_4 _), compared_ge]
    cases rev : bs.reverse with
    | nil =>
      have : bs = [] := by simpa using congrArg List.reverse rev
      subst bs
      simp only [List.length_nil, Nat.add_zero] at src
      rw [ite_eq_right (by simp [begin, src])]
      exact ⟨_, rfl, Writes.nil Frame.refl.cmp⟩
    | cons b xs =>
      have eq : bs = xs.reverse ++ [b] := by simpa using congrArg List.reverse rev
      subst bs
      rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at fits src dst
      obtain ⟨init, last⟩ := bytesAt.append.mp buf
      have test : (!decide (s.get .X11 ≤ s.get .X2)) = true := by
        rw [src, begin, Bool.not_eq_true', decide_eq_false_iff_not,
          ofNat_ge (by omega) (by omega)]
        omega
      let u := compared s .X2 (s.get .X11)
      obtain ⟨v, copy, w, next, out⟩ := backByte (i := i+xs.reverse.length) (s := u)
        (a := a+xs.reverse.length) (gas+2+8*xs.reverse.length)
        (by omega) (by omega) src dst (bytesAt.cons.mp last).1
      have step := w.before (s := s) Frame.refl.cmp
      obtain ⟨t, run, writes⟩ := ih xs.reverse
        (show xs.reverse.length < (xs.reverse ++ [b]).length by simp)
        (by omega) next out ((step.reg _ (by decide)).trans begin)
        (step.preserve (by rw [List.length_singleton]; omega) init (by omega) (by omega))
      rw [ite_eq_left test, List.length_append, List.length_singleton, show gas+8*(xs.reverse.length + 1) = gas+2+8*xs.reverse.length+6 by omega]
      exact ⟨t, copy.trans run, step.snoc writes (by omega)⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Store
