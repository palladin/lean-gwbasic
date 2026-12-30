import GWBasic.Proofs.Interactive.Packed.Pair

/-! The writeMantissa loop stores all but the top two bytes.
X21 counts the remaining iterations and X19 advances one byte at a time. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {s : CPU.State} {a k : Nat}

theorem endian_succ (n k : Nat) :
    littleEndian n (k+1) = n.toUInt8 :: littleEndian (n/256) k := by
  unfold littleEndian
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, Nat.shiftRight_zero]
  congr 2
  funext i
  simp only [Function.comp_apply, Nat.mul_succ, Nat.add_comm (8*i) 8, Nat.shiftRight_add]
  rw [Nat.shiftRight_eq_div_pow n 8]

def loopRegs : List XReg := [.X17, .X19, .X21, .X27]

theorem store_step (pos : s.get .X19 = .ofNat 64 a) (fits : a < 65536)
    (base : s.get .X0 = 256) (cnt : s.get .X21 = .ofNat 64 (k+1)) (bound : k < 8)
    (gas : Nat) :
    ∃ t, Writes s t a [(s.get .X17).toNat.toUInt8] loopRegs ∧
      t.get .X19 = .ofNat 64 (a+1) ∧ t.get .X17 = s.get .X17 / 256 ∧
      t.get .X21 = .ofNat 64 k ∧
      exec (gas+7) pc%L.writeMantissa s = exec gas (if k = 0 then pc%L.writeMantissa_28 else pc%L.writeMantissa) t := by
  have save : exec (gas+7) pc%L.writeMantissa s = exec (gas+4) pc%L.writeMantissa_12 (store s .X17) := by
    scan_pc L.writeMantissa .. L.writeMantissa_8
    simp [get_put, get_write, store]
  obtain ⟨write, next⟩ := store_byte pos fits .X17
  let t := store s .X17
  let u := t.put .X17 (t.get .X17 / t.get .X0)
  let v := compared (u.put .X21 (u.get .X21 - 1)) .X21 0
  have fr : Frame t v [.X17, .X21] := ((Frame.refl.put (by decide)).put (by decide)).cmp
  have same (r : XReg) (h : r ∉ [.X19, .X27]) : t.get r = s.get r := write.reg r h
  have count : v.get .X21 = .ofNat 64 k := by
    simp [v, u, get_compared, get_put, same .X21 (by decide), cnt, BitVec.ofNat_add]
    rw [BitVec.add_sub_cancel]
  rw [byte_nat] at write
  refine ⟨v, (write.weaken (by decide)).after (fr.weaken (by decide)),
    (fr.reg _ (by decide)).trans next, ?_, count, ?_⟩
  · simp [v, u, get_compared, get_put, same .X17 (by decide), same .X0 (by decide), base]
  · have eq : v.equal = true ↔ k = 0 := by
      change (v.get .X21 == 0) = true ↔ _
      rw [beq_iff_eq, count, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [save]
    scan_pc L.writeMantissa_12 .. L.writeMantissa_24
    change exec gas (if !v.equal then pc%L.writeMantissa else pc%L.writeMantissa_28) v = _
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, eq, ite_not]

theorem store_low (pos : s.get .X19 = .ofNat 64 a) (fits : a+k ≤ 65536)
    (base : s.get .X0 = 256) (cnt : s.get .X21 = .ofNat 64 k)
    (positive : 0 < k) (bound : k ≤ 8) (gas : Nat) :
    ∃ t, Writes s t a (littleEndian (s.get .X17).toNat k) loopRegs ∧
      t.get .X19 = .ofNat 64 (a+k) ∧ (t.get .X17).toNat = (s.get .X17).toNat / 256^k ∧
      exec (gas+7*k) pc%L.writeMantissa s = exec gas pc%L.writeMantissa_28 t := by
  induction k generalizing a s with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨t, write, next, low, count, run⟩ :=
      store_step pos (by omega) base cnt (by omega) (gas+7*k)
    rw [Nat.mul_succ, ← Nat.add_assoc gas, run, endian_succ]
    have div : (t.get .X17).toNat = (s.get .X17).toNat / 256 := by
      rw [low, BitVec.toNat_udiv]; rfl
    by_cases zero : k = 0
    · subst k
      exact ⟨t, write, next, div, rfl⟩
    · rw [ite_eq_right zero]
      obtain ⟨u, writes, last, mag, done⟩ := ih next (by omega)
        ((write.reg _ (by decide)).trans base) count (by omega) (by omega)
      rw [div] at writes mag
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ] at mag
      rw [show a+(k+1) = a+1+k by omega]
      exact ⟨u, write.join writes, last, mag, done⟩

end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
