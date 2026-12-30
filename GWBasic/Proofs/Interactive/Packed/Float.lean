import GWBasic.Proofs.Interactive.Packed.Mantissa

/-! writePacked stores the low bytes, removes the implicit high
bit on a positive value, then writes the top byte and exponent. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {s : CPU.State} {a k : Nat}

def top (x e : Word) : Word := if e = 0 then x else x-128

def encoded (k n : Nat) (e : Word) : List UInt8 :=
  littleEndian n k ++ [CPU.byte (top (.ofNat 64 (n / 256^k)) e), CPU.byte e]

private theorem write_high (pos : s.get .X19 = .ofNat 64 a) (fits : a+2 ≤ 65536)
    (sign : s.get .X23 = 0) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Writes s t a
      [CPU.byte (top (s.get .X17) (s.get .X14)), CPU.byte (s.get .X14)] clobbered ∧
      t.get .X19 = .ofNat 64 (a+2) ∧ exec (gas+13) pc%L.writeMantissa_28 s = exec g (CPU.returnPC s .X30) t := by
  scan_pc L.writeMantissa_28 .. L.writeMantissa_32
  rw [ite_eq_right (by simp [compared_eq, sign])]
  scan_pc L.writeMantissa_36 .. L.writeMantissa_40
  let v := compared (compared s .X23 0) .X14 0
  have fv : Frame s v [] := Frame.refl.cmp.cmp
  by_cases zero : s.get .X14 = 0#64
  · rw [ite_eq_left (by simp [compared_eq, get_compared, zero]), top, ite_eq_left (by exact zero)]
    obtain ⟨u, write, last, run⟩ := pair ((fv.reg _ (by decide)).trans pos) fits (gas+2)
    rw [fv.reg _ (by decide), fv.reg _ (by decide)] at write
    rw [fv.ret] at run
    exact ⟨gas+2, u, by omega, (write.weaken (by decide)).before (fv.weaken (by decide)),
      last, run⟩
  · rw [ite_eq_right (by simp [compared_eq, get_compared, zero]), top, ite_eq_right (by exact zero)]
    scan_pc L.writeMantissa_44 .. L.writeMantissa_48
    let t := v.put .X17 (v.get .X17 - 128)
    have fr : Frame s t [.X17] := (fv.weaken (by decide)).put (by decide)
    obtain ⟨u, write, last, run⟩ := pair ((fr.reg _ (by decide)).trans pos) fits gas
    have low : t.get .X17 = s.get .X17 - 128 := by simp [t, v, get_put, get_compared]
    rw [low, fr.reg _ (by decide)] at write
    rw [fr.ret] at run
    exact ⟨gas, u, Nat.le_refl _, (write.weaken (by decide)).before (fr.weaken (by decide)),
      last, run⟩

theorem startFloat (s : CPU.State) (code : s.get .X15 = .ofNat 64 (k+2))
    (width : k = 2 ∨ k = 6) (gas : Nat) :
    ∃ t, Frame s t [.X0, .X17, .X21] ∧ t.get .X0 = 256 ∧
      t.get .X21 = .ofNat 64 k ∧ (t.get .X17).toNat = (s.get .X17).toNat / 256 ∧
      exec (gas+5+prefixCost) pc%L.writePacked s = exec gas pc%L.writeMantissa t := by
  have ne : s.get .X15 ≠ 2#64 := by rw [code]; rcases width with rfl | rfl <;> decide
  have numeric : s.get .X15 ≠ 1#64 := by rw [code]; rcases width with rfl | rfl <;> decide
  rw [beginFloat _ ne numeric]
  refine ⟨_, ?_, ?_, ?_, ?_, rfl⟩
  · keep_registers
  · simp [get_put, get_compared]
  · simp only [get_put, get_compared, ite_true, reduceCtorEq, ite_false, code]
    rcases width with rfl | rfl <;> decide
  · simp only [get_put, get_compared, ite_true, reduceCtorEq, ite_false, BitVec.toNat_udiv]; rfl

theorem write_float (pos : s.get .X19 = .ofNat 64 a) (fits : a+(k+2) ≤ 65536)
    (code : s.get .X15 = .ofNat 64 (k+2)) (width : k = 2 ∨ k = 6)
    (sign : s.get .X23 = 0) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Writes s t a
      (encoded k ((s.get .X17).toNat / 256) (s.get .X14)) clobbered ∧
      t.get .X19 = .ofNat 64 (a+(k+2)) ∧ exec (gas+payloadCost) pc%L.writePacked s = exec g (CPU.returnPC s .X30) t := by
  obtain ⟨l, budget⟩ : ∃ l, gas ≤ l ∧ gas+payloadCost = l+13+7*k+5+prefixCost :=
    ⟨gas+payloadCost-18-7*k-prefixCost, by unfold prefixCost payloadCost; omega⟩
  obtain ⟨v, fr, base, count, mag, run⟩ := startFloat s code width (l+13+7*k)
  obtain ⟨t, low, addr, quotient, go⟩ := store_low ((fr.reg _ (by decide)).trans pos)
    (by omega) base count (by omega) (by omega) (l+13)
  obtain ⟨g, u, enough, high, last, done⟩ := write_high addr (by omega)
    ((low.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans sign)) l
  have exp : t.get .X14 = s.get .X14 :=
    (low.reg _ (by decide)).trans (fr.reg _ (by decide))
  have topWord : t.get .X17 = .ofNat 64 ((s.get .X17).toNat / 256 / 256^k) := by
    rw [← mag, ← quotient]; simp
  rw [topWord, exp] at high
  rw [low.ret, fr.ret] at done
  rw [mag] at low
  rw [budget.2, run, go, done, ← Nat.add_assoc a k 2]
  refine ⟨g, u, by omega, ?_, last, rfl⟩
  have prior : Writes s t a (littleEndian ((s.get .X17).toNat / 256) k) clobbered :=
    (low.weaken (by decide)).before (fr.weaken (by decide))
  apply prior.join
  simpa only [littleEndian, List.length_map, List.length_range] using high

end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
