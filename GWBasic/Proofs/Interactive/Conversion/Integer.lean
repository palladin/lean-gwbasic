import GWBasic.Proofs.Interactive.Conversion.Narrow
import GWBasic.Proofs.Interactive.Format.Nearest

/-! The integer thresholds are asymmetric. Rounding accepts magnitude
32768 only when the sign is negative. -/

namespace GWBasic.Proofs.Interactive.Entry.Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open Packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

def signed (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n

def integerResult (neg : Bool) (n : Nat) : Evaluation Value :=
  let z := signed neg n
  if -32768 ≤ z ∧ z ≤ 32767 then .ok (.integer z.toInt16) else .error .overflow

theorem integerCoercion (h : v.kind ≠ .integer) :
    v.coerceTo .integer = integerResult v.negative v.nearest.natAbs := by
  have eq : signed v.negative v.nearest.natAbs = v.nearest := by
    unfold signed Value.nearest
    cases v.negative <;> cases v <;> simp
  rw [integerResult, eq]
  by_cases ok : -32768 ≤ v.nearest ∧ v.nearest ≤ 32767 <;> cases v <;>
    first | exact False.elim (h rfl) | simp only [Value.coerceTo, Value.convert, Bool.and_eq_true,
      decide_eq_true_eq, ok, ite_false]; rfl

theorem tiny (valid : Storable p x) (lt : x.e < 128) : x.nearest p = 0 := by
  have top : x.m < 2^(p.width+8) := by
    rcases valid with rfl | ⟨normal, _⟩
    · exact Nat.pow_pos (by decide)
    · exact normal.2
  have le : p.width+8 ≤ Format.shifts p x := by unfold Format.shifts; omega
  have small := Nat.lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  rw [Format.nearest_eq (by omega), Nat.div_eq_of_lt small]

theorem positive (valid : Storable p x) (lo : 128 ≤ x.e) (hi : x.e < 145) :
    0 < x.nearest p := by
  have max : x.e ≤ 128+(p.width : Int) := by cases p <;> simp [Precision.width]; all_goals omega
  have le : Format.shifts p x ≤ p.width+7 := by unfold Format.shifts; omega
  rcases valid with rfl | ⟨normal, _⟩
  · contradiction
  have lower := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) le) normal.1
  have := Nat.div_pos lower (Nat.pow_pos (by decide))
  rw [Format.nearest_eq max]
  omega

theorem large (valid : Storable p x) (lo : 145 ≤ x.e) : 32768 < x.nearest p := by
  rcases valid with rfl | ⟨normal, _⟩
  · contradiction
  let d := x.e - 128 - (p.width : Int)
  have lower : x.m ≤ x.m <<< d.toNat := by
    rw [Nat.shiftLeft_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have le : (-d).toNat ≤ p.width-17 := by unfold d; omega
  have lim : 2^(-d).toNat ≤ 2^(p.width-17) := Nat.pow_le_pow_right (by decide) le
  have grow : 2^(p.width+7)/2^(p.width-17) ≤ (x.m <<< d.toNat) / 2^(p.width-17) :=
    Nat.div_le_div_right (Nat.le_trans normal.1 lower)
  have small : (x.m <<< d.toNat) / 2^(p.width-17) ≤ (x.m <<< d.toNat) / 2^(-d).toNat :=
    Nat.div_le_div_left lim (Nat.pow_pos (by decide))
  have floor : 2^(p.width+7)/2^(p.width-17) = 16777216 := by cases p <;> decide
  rw [floor] at grow
  rw [Magnitude.nearest]
  change 32768 < (((x.m <<< d.toNat) >>> (-d).toNat) + 128) / 256
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem asInt (h : s.get .X15 = 2) (mag : (s.get .X17).toNat = n)
    (sg : s.get .X23 = signWord neg) (nz : 0 < n) :
    Stage s (integerResult neg n) := by
  unfold integerResult
  dsimp only
  split
  · rename_i ok
    have inRange : (signed neg n).toInt16.toInt = signed neg n :=
      Int16.toInt_ofInt_of_le (by omega) (by omega)
    apply Stage.ordinary
    refine ⟨?_, h, ?_⟩
    · simp [Value.negative, Int16.lt_iff_toInt_lt, inRange, sg]
      cases neg <;> simp [signed, nz, show ¬(n:Int) < 0 by omega]
    · rw [mag, inRange]; cases neg <;> simp [signed]
  · rename_i bad
    apply Stage.invalid h
    rw [limit, sg, BitVec.le_def, mag]
    cases neg <;> simp [signed, signWord] at bad ⊢ <;> omega

end GWBasic.Proofs.Interactive.Entry.Conversion
