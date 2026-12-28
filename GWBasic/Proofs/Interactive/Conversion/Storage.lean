import GWBasic.Proofs.Interactive.Packed.Scalar
import GWBasic.Proofs.Spec.Numeric

/-! The register representation of an MBF number is independent of
the payload of an exponent-zero word. Packing a rounded, normalized
magnitude and reading it back also preserves the sign. -/

namespace GWBasic.Proofs.Interactive.Entry.Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open Packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

theorem storage (v : Value) : Holds s (storageValue v) ↔ Holds s v := by
  cases v with
  | integer => rfl
  | single f | double f =>
    rw [storageValue]
    split
    · rename_i h
      simp [Holds, Value.negative, Precision.width, sign, unpack, h]
    · rfl

theorem single_pack (ok : Normal .single x.m) (pos : 0 < x.e) (hi : x.e ≤ 255)
    (aligned : x.m % 256 = 0) (neg : Bool) :
    let v := pack .single neg x
    v.negative = neg ∧ ∀ s, Number .single x s → s.get .X23 = signWord neg → Holds s v := by
  have nz := ok.nonzero
  simp [Normal, Precision.width] at ok
  have signBit : sign .single
      ((x.e.toNat * 16777216 + (if neg then 8388608 else 0) + x.m/256 % 8388608) % 4294967296) = neg := by
    cases neg <;> simp [sign, Precision.width, Nat.testBit_eq_decide_div_mod_eq] <;> omega
  have read : unpack .single
      ((x.e.toNat * 16777216 + (if neg then 8388608 else 0) + x.m/256 % 8388608) % 4294967296) = x := by
    cases neg <;> simp [unpack, Precision.width] <;> split
    all_goals first | omega | cases x; simp at *; omega
  have ne : ¬x.e ≤ 0 := by omega
  simp [pack, Precision.width, nz, ne, Holds, Value.negative, signBit, read]
  exact fun _ a b => ⟨b, a⟩

theorem double_pack (ok : Normal .double x.m) (pos : 0 < x.e) (hi : x.e ≤ 255)
    (aligned : x.m % 256 = 0) (neg : Bool) :
    let v := pack .double neg x
    v.negative = neg ∧ ∀ s, Number .double x s → s.get .X23 = signWord neg → Holds s v := by
  have nz := ok.nonzero
  simp [Normal, Precision.width] at ok
  have signBit : sign .double
      ((x.e.toNat * 72057594037927936 + (if neg then 36028797018963968 else 0) +
        x.m/256 % 36028797018963968) % 18446744073709551616) = neg := by
    cases neg <;> simp [sign, Precision.width, Nat.testBit_eq_decide_div_mod_eq] <;> omega
  have read : unpack .double
      ((x.e.toNat * 72057594037927936 + (if neg then 36028797018963968 else 0) +
        x.m/256 % 36028797018963968) % 18446744073709551616) = x := by
    cases neg <;> simp [unpack, Precision.width] <;> split
    all_goals first | omega | cases x; simp at *; omega
  have ne : ¬x.e ≤ 0 := by omega
  simp [pack, Precision.width, nz, ne, Holds, Value.negative, signBit, read]
  exact fun _ a b => ⟨b, a⟩

theorem packHolds (regs : Number p x s) (ok : Storable p x) (aligned : x.m % 256 = 0)
    (zero : x.m = 0 → neg = false) (sg : s.get .X23 = signWord neg) :
    Holds s (pack p neg x) := by
  rcases ok with rfl | ⟨normal, pos, hi⟩
  · specialize zero rfl
    subst neg
    cases p <;> exact ⟨sg, regs⟩
  · cases p with
    | single => exact (single_pack normal pos hi aligned neg).2 s regs sg
    | double => exact (double_pack normal pos hi aligned neg).2 s regs sg

end GWBasic.Proofs.Interactive.Entry.Conversion
