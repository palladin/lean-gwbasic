import GWBasic.Proofs.Interactive.Decimal.Scale
import GWBasic.Proofs.Interactive.Packed.Normalize

/-! Agreement of the two finite representations with arbitrary
source integers and signed decimal powers. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

decimal_images

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
open GWBasic.Proofs.Interactive.Entry.Packed (Number Normal Storable)

variable {w : Environment} {n i gas reserve : Nat} {xs out : List UInt8}
  {s t : CPU.State} {prec : Precision} {x : Magnitude}

open Spec.MBF (fromNat scale)
variable {num places : Nat} {z : Int}

structure PowerCount (z : Int) (word : Word) (k : Nat) : Prop where
  word_eq : word = counterWord (decide (z ≥ 0)) k
  bound : k ≤ 768
  cap : min k 86 = min z.natAbs 86

theorem power_count (z : Int) (places : Nat) (small : places ≤ 255) :
    ∃ k, PowerCount (z - places) (bias z - .ofNat 64 places) k := by
  let v := max (-512) (min z 512) - places
  refine ⟨v.natAbs, ?_, ?_, ?_⟩
  · rw [bias, counterWord, ← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold v
    simp only [decide_eq_true_eq]
    split <;> omega
  · unfold v; omega
  · unfold v; omega

theorem count_positive {k : Nat} {word : Word} (h : PowerCount z word k) :
    1025 ≤ word ↔ 0 < z := by
  rw [h.word_eq, counterWord, BitVec.le_def, BitVec.toNat_ofNat]
  change 1025 ≤ _ ↔ _
  have := h.bound
  have := h.cap
  simp only [decide_eq_true_eq]
  split <;> omega

theorem counted_scale {k : Nat} (sink : Sink w n i xs out prec s)
    (regs : Number prec x s) (ok : Normal prec x.m) (lo : 0 ≤ x.e) (hi : x.e ≤ 255)
    (valid : x.e = 0 → 0 < z) (count : PowerCount z (s.get .X16) k)
    (fuel : reserve + 4 + allowance xs + 170 + 37 * min z.natAbs 86 ≤ gas) :
    Written w n out xs reserve
      (finishValue prec (firstScale prec (decide (z ≥ 0)) x z.natAbs)) (exec gas pc%L.applyPower s) := by
  have check : x.e = 0 → decide (z ≥ 0) = true ∧ k > 0 := by
    intro hz
    have := valid hz
    have := count.cap
    rw [decide_eq_true_eq]; omega
  have := (distance_bounds lo hi (fun hz => (check hz).1)).2
  have := count.cap
  exact scale_loop sink regs ok lo hi check count.word_eq count.bound (by omega) (by omega)

theorem nonzero_decimal (prec : Precision) (nz : num ≠ 0) (z : Int) :
    Spec.MBF.decimal prec num z =
      finishValue prec (scale prec (decide (z ≥ 0)) z.natAbs (fromNat prec num)) := by
  unfold Spec.MBF.decimal
  simp only [beq_eq_false_iff_ne.mpr nz, Bool.false_and, Bool.false_eq_true, ite_false]
  rfl

theorem huge_decimal (prec : Precision) (large : 2^127 ≤ num) (z : Int) :
    Spec.MBF.decimal prec num z = (Spec.MBF.largest prec false, true) := by
  have nz : num ≠ 0 := by omega
  have : 255 < (fromNat prec num).e := by
    have := (Nat.le_log2 nz).mpr large
    simp [fromNat, nz]
    omega
  rw [nonzero_decimal prec nz, scale_stop _ _ _ (Or.inr this), finish_overflow _ this]

theorem same_decimal (prec : Precision) (h : Coefficient (s.get .X17) (s.get .X21) num)
    (z : Int) : Spec.MBF.decimal prec num z = Spec.MBF.decimal prec (Packed.Normalize.limbs s) z := by
  change min (Packed.Normalize.limbs s) (2^127) = min num (2^127) at h
  by_cases large : 2^127 ≤ num
  · rw [huge_decimal prec large, huge_decimal prec (by omega : 2^127 ≤ Packed.Normalize.limbs s)]
  · rw [show num = Packed.Normalize.limbs s by omega]

def seed (prec : Precision) : Magnitude := ⟨2^(prec.width + 7), 0⟩

theorem seed_normal (prec : Precision) : Normal prec (seed prec).m := by
  cases prec <;> simp [seed, Precision.width, Normal]

theorem zero_positive (prec : Precision) (pos : 0 < z) :
    Spec.MBF.decimal prec 0 z =
      finishValue prec (firstScale prec (decide (z ≥ 0)) (seed prec) z.natAbs) := by
  unfold Spec.MBF.decimal
  simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, pos, ite_true,
    decide_eq_true (show z ≥ 0 by omega)]
  rw [show z.natAbs = (z.toNat-1)+1 by omega, firstScale]
  rfl

theorem zero_other (prec : Precision) (nonpos : ¬ 0 < z) :
    Spec.MBF.decimal prec 0 z = (Spec.MBF.pack prec false ⟨0, 0⟩, false) := by
  unfold Spec.MBF.decimal
  simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, nonpos, ite_false]
  rw [show fromNat prec 0 = ⟨0, 0⟩ from rfl, scale_stop _ _ _ (Or.inl (Int.le_refl _))]
  rfl

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
