import GWBasic.Proofs.Interactive.Packed.Float
import GWBasic.Proofs.Interactive.Packed.Format

/-! Byte-level correspondence with the independent MBF format.
When the implicit bit is removed the lower bytes are unaffected.
The two remaining bytes hold the sign and exponent. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

open Spec.MBF (Precision Magnitude)

theorem low_bytes (k : Nat) {m n : Nat} (eq : m % 256^k = n % 256^k) :
    littleEndian m k = littleEndian n k := by
  induction k generalizing m n with
  | zero => rfl
  | succ k ih =>
    rw [endian_succ, endian_succ, List.cons.injEq]
    rw [Nat.pow_succ] at eq
    constructor
    · apply UInt8.toNat_inj.mp
      have div : 256 ∣ 256^k * 256 := Nat.dvd_mul_left _ _
      have h := congrArg (· % 256) eq
      rw [Nat.mod_mod_of_dvd _ div, Nat.mod_mod_of_dvd _ div] at h
      exact h
    · apply ih
      rw [← Nat.mod_mul_left_div_self, ← Nat.mod_mul_left_div_self, eq]

theorem endian_last (n k : Nat) :
    littleEndian n (k+1) = littleEndian n k ++ [(n/256^k).toUInt8] := by
  unfold littleEndian
  rw [List.range_succ, List.map_append, List.map_singleton, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem encoded_spec {k m e : Nat} (width : k = 2 ∨ k = 6)
    (lo : 128 * 256^k ≤ m) (hi : m < 256 * 256^k)
    (positive : 0 < e) (bound : e ≤ 255) :
    let bits := e * (256 * 256^k) + m % (128 * 256^k)
    encoded k m (.ofNat 64 e) = littleEndian bits (k+2) := by
  intro bits
  have eq : m % 256^k = bits % 256^k := by
    unfold bits
    rcases width with rfl | rfl <;> omega
  have nz : BitVec.ofNat 64 e ≠ 0 := by
    rw [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; change ¬e % 2^64 = 0; omega
  rw [encoded, low_bytes k eq, top, ite_eq_right nz, byte_nat, byte_nat,
    endian_last bits (k+1), endian_last bits k, List.append_assoc, List.singleton_append]
  congr 1
  rw [List.cons.injEq, List.cons.injEq]
  refine ⟨?_, ?_, rfl⟩
  · apply UInt8.toNat_inj.mp
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    change (2^64 - 128 + (m / 256^k) % 2^64) % 2^64 % 256 = (bits / 256^k) % 256
    unfold bits
    rcases width with rfl | rfl <;> omega
  · apply UInt8.toNat_inj.mp
    rw [BitVec.toNat_ofNat]
    change e % 2^64 % 256 = (bits / 256^(k+1)) % 256
    unfold bits
    rcases width with rfl | rfl <;> omega

theorem encoded_float {prec : Precision} {x : Magnitude} (valid : Storable prec x) :
    encoded (lowCount prec) (x.m/256) (.ofNat 64 x.e.toNat) =
      valueBytes (Spec.MBF.pack prec false x) := by
  rcases valid with rfl | ⟨normal, pos, bound⟩
  · cases prec <;> decide +kernel
  have limits : 128 * 256^lowCount prec ≤ x.m / 256 ∧
      x.m / 256 < 256 * 256^lowCount prec := by
    cases prec <;> simp [Normal, lowCount, Precision.width] at normal ⊢ <;> omega
  have nz := normal.nonzero
  have exp : 0 < x.e.toNat := by omega
  have fits : x.e.toNat ≤ 255 := by omega
  rw [encoded_spec (lowCount_width prec) limits.1 limits.2 exp fits]
  cases prec <;> simp [Spec.MBF.pack, nz, show ¬x.e ≤ 0 from by omega, Precision.width,
    valueBytes, lowCount]
  all_goals congr 1 <;> omega

end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
