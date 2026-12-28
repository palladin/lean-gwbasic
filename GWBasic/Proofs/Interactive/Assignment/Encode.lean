import GWBasic.Proofs.Interactive.Conversion.Storage

/-! Assigning an MBF value writes the sign and exponent as part of
the payload. The all-zero exponent represents zero regardless of the
other bits. -/

namespace GWBasic.Proofs.Interactive.Entry.Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value)
open Spec.MBF (Precision Magnitude pack unpack sign)

variable {s : CPU.State} {v : Value} {a k n gas : Nat} {prec : Precision} {x : Magnitude}

def negativeBytes (k n : Nat) (e : Word) : List UInt8 :=
  littleEndian n k ++ [CPU.byte (.ofNat 64 (n / 256^k)), CPU.byte e]

private theorem asBytes {m e : Nat} (width : k = 2 ∨ k = 6)
    (hi : m < 256 * 256^k) (_bound : e ≤ 255) :
    let bits := e * (256 * 256^k) + m
    negativeBytes k m (.ofNat 64 e) = littleEndian bits (k+2) := by
  intro bits
  have eq : m % 256^k = bits % 256^k := by
    unfold bits
    rcases width with rfl | rfl <;> omega
  rw [negativeBytes, low_bytes k eq, byte_nat, byte_nat, endian_last bits (k+1), endian_last bits k,
    List.append_assoc, List.singleton_append]
  congr 1
  rw [List.cons.injEq, List.cons.injEq]
  refine ⟨?_, ?_, rfl⟩
  all_goals
    apply UInt8.toNat_inj.mp
    simp only [BitVec.toNat_ofNat, UInt8.toNat_ofNat']
    unfold bits
    rcases width with rfl | rfl <;> omega

theorem negativeEncoded (valid : Storable prec x) :
    negativeBytes (lowCount prec) (x.m/256) (.ofNat 64 x.e.toNat) =
      valueBytes (pack prec true x) := by
  rcases valid with rfl | ⟨normal, pos, bound⟩
  · cases prec <;> decide +kernel
  have hi : x.m / 256 < 256 * 256^lowCount prec := by
    cases prec <;> simp [Normal, lowCount, Precision.width] at normal ⊢ <;> omega
  have nz := normal.nonzero
  rw [asBytes (lowCount_width prec) hi (by omega)]
  cases prec <;> simp [pack, nz, show ¬x.e ≤ 0 from by omega, Precision.width,
    valueBytes, lowCount]
  all_goals simp [Normal, Precision.width] at normal; congr 1 <;> omega

theorem singleStorage (w : Spec.MBF32) :
    storageValue (.single w) = pack .single (sign .single w.bits.toNat)
      (unpack .single w.bits.toNat) := by
  have := w.bits.toNat_lt
  by_cases zero : w.bits.toNat / 16777216 = 0
  · simp [storageValue, pack, unpack, Precision.width, zero]
  have pos : 0 < w.bits.toNat / 16777216 := by omega
  simp [storageValue, pack, unpack, sign, Precision.width, zero, Nat.testBit_eq_decide_div_mod_eq]
  cases w
  dsimp only at *
  congr 1
  apply UInt32.toNat_inj.mp
  simp
  split
  · omega
  · split <;> omega

theorem doubleStorage (w : Spec.MBF64) :
    storageValue (.double w) = pack .double (sign .double w.bits.toNat)
      (unpack .double w.bits.toNat) := by
  have := w.bits.toNat_lt
  by_cases zero : w.bits.toNat / 72057594037927936 = 0
  · simp [storageValue, pack, unpack, Precision.width, zero]
  have pos : 0 < w.bits.toNat / 72057594037927936 := by omega
  simp [storageValue, pack, unpack, sign, Precision.width, zero, Nat.testBit_eq_decide_div_mod_eq]
  cases w
  dsimp only at *
  congr 1
  apply UInt64.toNat_inj.mp
  simp
  split
  · omega
  · split <;> omega

end GWBasic.Proofs.Interactive.Entry.Packed
