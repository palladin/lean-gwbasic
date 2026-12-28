import GWBasic.Proofs.Interactive.Print.Scan

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code spaces)

variable {m : CPU.State} {stop : Nat} {ys tail : Code}

verify_pc L.stringEnd_8 .. L.moreString_12

abbrev writeRegs : List XReg := [.X0,.X14,.X27,.X30]

theorem write {i : Nat} {bs : List UInt8} (h : Span m i bs) (gas : Nat) :
    ∃ t, exec (gas+2+7*bs.length) pc%L.moreString m = output bs (exec gas pc%L.moreString_8 t) ∧ Frame m t writeRegs := by
  induction bs generalizing m i with
  | nil =>
    rw [List.length_nil, Nat.mul_zero, Nat.add_zero]
    execute_pc L.moreString .. L.moreString_4
    rw [ite_eq_right (by simp [compared_ge, h.start, h.stop])]
    exact ⟨_,rfl,Frame.refl.cmp⟩
  | cons b bs ih =>
    let a := compared m .X14 (m.get .X15)
    have fa : Frame m a writeRegs := Frame.refl.cmp
    have small := h.bound
    rw [List.length_cons] at small
    have test : (!a.ge) = true := by
      rw [compared_ge, Bool.not_eq_true', decide_eq_false_iff_not, h.start, h.stop,
        List.length_cons, Store.ofNat_ge (by omega) (by omega)]
      omega
    let d := ((a.put .X27 (mask (a.get .X14))).put .X0 (CPU.widen (a.read (mask (a.get .X14))))).put
      .X30 pc%L.writeString_12
    have fd : Frame m d writeRegs := ((fa.put (by decide)).put (by decide)).put (by decide)
    have back : CPU.returnPC d .X30 = pc%L.writeString_12 := by simp [CPU.returnPC, d, get_put]; rfl
    obtain ⟨hd,tl⟩ := bytesAt.cons.mp h.bytes
    have ch : CPU.byte (d.get .X0) = b := by
      simp [d, a, get_put, get_compared, h.start, small_mask (by omega : i < 65536), byte_widen]
      exact hd
    let c := d.put .X14 (d.get .X14+1)
    have fc : Frame m c writeRegs := fd.put (by decide)
    have next : Span c (i+1) bs := by
      refine ⟨?_,?_,by omega,tl.same fc.mem⟩
      · simp [c, d, a, get_put, get_compared, h.start, BitVec.ofNat_add]
      · rw [fc.reg _ (by decide), h.stop, List.length_cons,
          show i+(bs.length+1) = i+1+bs.length by omega]
    obtain ⟨t,run,ft⟩ := ih next
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc]
    execute_pc L.moreString .. L.moreString_4
    rw [BitVec.shiftLeft_zero, ite_eq_left test]
    execute_pc L.writeString .. L.writeString_8
    simp only [get_put, ite_true, read_put]
    rw [device_put, ch]
    refine ⟨t,?_,fc.trans ft⟩
    change (Freer.impure (.writeByte b) fun _ => exec (gas+2+7*bs.length+1)
      (CPU.returnPC d .X30) d) = _
    rw [back, more (step%L.writeString_12 _), run]
    rfl

verify_pc L.moreString_16 .. L.stringSpace_20

private theorem closeSpace : DropOne pc%L.moreString_16 pc%L.printFirst := by drop_one L.moreString_16 to L.printFirst

theorem skipClosing (close : Closing ys tail) (cur : Cursor stop ys m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4+leading (packed tail)*6+3) pc%L.moreString_8 m = exec g pc%L.printFirst t ∧
      Frame m t scanRegs ∧ Cursor stop (spaces tail) t := by
  let a := compared m .X1 34
  have fa : Frame m a [] := Frame.refl.cmp
  execute_pc L.moreString_8 .. L.moreString_12
  rcases close with ⟨rfl,rfl⟩ | rfl
  · rw [ite_eq_left (by rw [compared_eq, cur.val]; rfl)]
    exact ⟨_,a,by omega,rfl,fa.weaken (by decide),cur.keep fa⟩
  rw [ite_eq_right (by rw [compared_eq, cur.val, head_cons]; decide)]
  obtain ⟨t,run,ft,last⟩ := closeSpace.run (cur.keep fa) rfl gas
  exact ⟨gas,t,Nat.le_refl _,run,(fa.weaken (by decide)).trans ft,last⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
