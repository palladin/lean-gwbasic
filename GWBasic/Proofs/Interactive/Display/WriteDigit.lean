import GWBasic.Proofs.Interactive.Display.Measure
import GWBasic.Proofs.Interactive.Store.WriteRecord

namespace GWBasic.Proofs.Interactive.Entry.Display

display_images

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Store (ofNat_ge)

verify_pc L.writeDigit .. L.writeDigit_32

theorem modNat {x y : Nat} (hx : x < 2^64) (_hy : y < 2^64) :
    BitVec.ofNat 64 x - (BitVec.ofNat 64 (x/y) * .ofNat 64 y) = .ofNat 64 (x % y) := by
  have bound : x/y*y ≤ x := Nat.div_mul_le_self x y
  rw [← BitVec.ofNat_mul, ← BitVec.toNat_inj, BitVec.toNat_sub_of_le
    ((ofNat_ge (by omega) hx).mpr bound), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : x/y*y < 2^64),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le x y) hx), Nat.mod_eq_sub_mul_div, Nat.mul_comm]

abbrev digitRegs : List XReg := [.X0, .X16, .X21, .X22, .X30]

variable {s : CPU.State} {n k : Nat}

private theorem writeOne (gas : Nat) (small : n ≤ 65535) (bound : k ≤ 4)
    (value : s.get .X16 = .ofNat 64 n) (p : s.get .X21 = .ofNat 64 (10^k)) :
    ∃ t, segment (gas+5) pc%L.writeDigit s = Trace.put (digit (n/10^k)) (segment gas pc%L.writeDigit_16 t) ∧
      Frame s t digitRegs ∧ t.get .X16 = .ofNat 64 (n%10^k) ∧ t.get .X21 = .ofNat 64 (10^k) := by
  have div := divNat (by omega : n < 2^64) (power_bound bound)
  have rem := modNat (by omega : n < 2^64) (power_bound bound)
  have byte : CPU.byte (BitVec.ofNat 64 (n / 10^k) + 48#64) = digit (n / 10^k) := by
    have := Nat.div_le_self n (10^k)
    rw [show (48#64) = .ofNat 64 48 from rfl, ← BitVec.ofNat_add]
    exact Store.lowByte (by omega)
  display_pc L.writeDigit .. L.writeDigit_12
  rw [segment_put]
  simp [get_put, value, p, div, rem, byte, CPU.returnPC]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_put, p]

private theorem reducePower (gas : Nat) (bound : k ≤ 4)
    (p : s.get .X21 = .ofNat 64 (10^k)) :
    ∃ t, segment (gas+4) pc%L.writeDigit_16 s = segment gas (if k = 0 then pc%L.writeDigit_32 else pc%L.writeDigit) t ∧
      Frame s t [.X0, .X21] ∧ t.get .X21 = .ofNat 64 (10^k / 10) := by
  let a := (s.put .X0 10).put .X21 (.ofNat 64 (10^k / 10))
  let t := compared a .X21 0
  have fr : Frame s t [.X0, .X21] := by unfold t a; keep_registers
  have next : t.get .X21 = .ofNat 64 (10^k / 10) := by simp [t, a, get_put, get_compared]
  have zero : t.equal = true ↔ k = 0 := by
    change (t.get .X21 == 0) = true ↔ _
    have := power_bound bound
    rw [beq_iff_eq, next, show (0 : Word) = .ofNat 64 0 from rfl, Store.ofNat_eq (by omega) (by decide)]
    cases k with
    | zero => decide
    | succ k =>
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      simp
  refine ⟨t, ?_, fr, next⟩
  display_pc L.writeDigit_16 .. L.writeDigit_28
  have dv : BitVec.ofNat 64 (10^k) / 10 = .ofNat 64 (10^k / 10) :=
    divNat (power_bound bound) (by decide : 10 < 2^64)
  simp only [get_put, show XReg.X0 ≠ .X21 by decide, ite_false, ite_true, p, dv]
  change segment _ (if !t.equal then pc%L.writeDigit else pc%L.writeDigit_32) t = _
  by_cases h : k = 0
  · rw [ite_eq_right (by simp [zero.mpr h]), ite_eq_left h]
  · rw [ite_eq_left (by simp [← Bool.not_eq_true, zero, h]), ite_eq_right h]

theorem writeDigit (gas : Nat) (small : n ≤ 65535) (bound : k ≤ 4)
    (value : s.get .X16 = .ofNat 64 n) (p : s.get .X21 = .ofNat 64 (10^k)) :
    ∃ t, segment (gas+1+9*(k+1)) pc%L.writeDigit s =
        Trace.emit (padded (k+1) n) (segment gas (CPU.returnPC s .X28) t) ∧ Frame s t digitRegs := by
  induction k generalizing n s with
  | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, padded]
      obtain ⟨a, run, fr, val, high⟩ := writeOne (gas+1+9*(k+1)+4) small bound value p
      obtain ⟨b, div, fr', next⟩ := reducePower (gas+1+9*(k+1)) bound high
      have keep := fr.trans (fr'.weaken (by decide))
      rw [ite_eq_right (by omega)] at div
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)] at next
      obtain ⟨t, tail, saved⟩ := ih (Nat.le_trans (Nat.mod_le _ _) small) (by omega)
        ((fr'.reg _ (by decide)).trans val) next
      rw [CPU.returnPC, keep.reg _ (by decide)] at tail
      exact ⟨t, by rw [run, div, tail, Trace.cons]; rfl, keep.trans saved⟩
  | zero =>
      rw [padded]
      obtain ⟨a, run, fr, val, high⟩ := writeOne (gas+1+4) small bound value p
      obtain ⟨b, div, fr', next⟩ := reducePower (gas+1) bound high
      have keep := fr.trans (fr'.weaken (by decide))
      refine ⟨b, ?_, keep⟩
      rw [run, div, ite_eq_left rfl, internal (step%L.writeDigit_32 _), CPU.returnPC, keep.reg _ (by decide)]
      rfl

end_images

end GWBasic.Proofs.Interactive.Entry.Display
