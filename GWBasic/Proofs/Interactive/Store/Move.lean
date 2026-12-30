import GWBasic.Proofs.Interactive.Store.Backward

namespace GWBasic.Proofs.Interactive.Entry.Store

both_images

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc L.resize_24 .. L.resize_36

abbrev moveRegs : List XReg := [.X2, .X11, .X15, .X19, .X20, .X27]

/-- The suffix starts at the end of the new record. Equal-sized
replacements leave the memory map untouched, even at zero bytes. -/
structure Moved (s t : CPU.State) (a : Nat) (bs : List UInt8) : Prop where
  bytes : bytesAt t a bs
  preserve : ∀ {i xs}, bytesAt s i xs → i + xs.length ≤ 65536 →
    i + xs.length ≤ a ∨ a + bs.length ≤ i → bytesAt t i xs
  reg : ∀ r : XReg, r ∉ moveRegs → t.get r = s.get r

variable {i a : Nat} {s t : CPU.State} {bs : List UInt8}

theorem Moved.ofWrites (w : Writes s t a bs moveRegs) (fit : a + bs.length ≤ 65536) :
    Moved s t a bs := ⟨w.bytes fit, fun h => w.preserve fit h, w.reg⟩

theorem move (gas reserve : Nat) (budget : reserve + 7 + 8*bs.length ≤ gas)
    (old : i + bs.length ≤ 61324) (new : a + bs.length ≤ 61324)
    (src : s.get .X2 = .ofNat 64 i) (dst : s.get .X15 = .ofNat 64 a)
    (limit : s.get .X11 = .ofNat 64 (i+bs.length))
    (endPtr : s.get .X8 = .ofNat 64 (a+bs.length)) (buf : bytesAt s i bs) :
    ∃ g t, reserve ≤ g ∧ exec gas pc%L.resize_24 s = exec g pc%L.writeRecord t ∧ Moved s t a bs := by
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+7+8*bs.length := ⟨gas-(7+8*bs.length), by omega⟩
  let u := compared s .X2 (s.get .X15)
  have fr : Frame s u moveRegs := Frame.refl.cmp
  have eq : u.equal = true ↔ i = a := by
    rw [show u = compared _ _ _ from rfl, compared_eq, beq_iff_eq,
        src, dst, ofNat_eq (by omega) (by omega)]
  have lt : (!u.ge) = true ↔ i < a := by
    rw [show u = compared _ _ _ from rfl, compared_ge, Bool.not_eq_true', decide_eq_false_iff_not,
        src, dst, ofNat_ge (by omega) (by omega), Nat.not_le]
  have first : exec (k+7+8*bs.length) pc%L.resize_24 s =
      exec (k+5+8*bs.length) (if u.equal then pc%L.writeRecord else pc%L.resize_32) u := by
    rw [show k+7+8*bs.length = k+5+8*bs.length+2 by omega,
      more (step%L.resize_24 _), BitVec.shiftLeft_zero, more (step%L.resize_28 _)]
  rw [first]
  by_cases same : i = a
  · subst i
    rw [ite_eq_left (eq.mpr rfl)]
    exact ⟨_, u, by omega, rfl, buf.same fr.mem, fun h _ _ => h.same fr.mem, fr.reg⟩
  rw [ite_eq_right (mt eq.mp same), show k+5+8*bs.length = k+4+8*bs.length+1 by omega, more (step%L.resize_32 _)]
  by_cases grow : i < a
  · rw [ite_eq_left (lt.mpr grow), show k+4+8*bs.length = k+2+8*bs.length+2 by omega]
    store_pc L.shiftRight .. L.shiftRight_4
    let v := u.put .X19 (u.get .X8)
    have frame : Frame s v moveRegs := fr.put (by decide)
    obtain ⟨t, run, moved⟩ := shiftRight (s := v) k (by omega : i ≤ a) (by omega)
      (by simp [v, get_put, u, get_compared, limit])
      (by simp [v, get_put, u, get_compared, endPtr])
      (by simp [v, get_put, u, get_compared, src]) (buf.same frame.mem)
    refine ⟨k, t, by omega, ?_, Moved.ofWrites ((moved.weaken (by decide)).before frame) (by omega)⟩
    simpa [v] using run
  · rw [ite_eq_right (mt lt.mp grow), show k+4+8*bs.length = k+1+2+8*bs.length+1 by omega,
      more (step%L.resize_36 _)]
    obtain ⟨t, run, moved⟩ := shiftLeft.run (s := u) (k+1) (by omega : a ≤ i) (by omega) src dst limit buf
    refine ⟨k, t, by omega, ?_, Moved.ofWrites ((moved.weaken (by decide)).before fr) (by omega)⟩
    exact run.trans (more (step%L.moreLeft_8 t))

end_images

end GWBasic.Proofs.Interactive.Entry.Store
