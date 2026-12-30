import GWBasic.Proofs.Interactive.Addition.Result

/-! Bounds on the aligned operands and the optional carry bit. -/

namespace GWBasic.Proofs.Interactive.Entry.Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add Packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

structure Larger (a b : Magnitude) : Prop where
  exp : b.e ≤ a.e
  man : b.e = a.e → b.m ≤ a.m

theorem limits (ok : Storable p x) : 0 ≤ x.e ∧ x.e ≤ 255 ∧ x.m < 2^(p.width+8) := by
  rcases ok with rfl | ⟨norm,pos,hi⟩
  · cases p <;> decide
  · exact ⟨by omega,hi,norm.2⟩

theorem align_bound {y : Magnitude} (a : Storable p x) (b : Storable p y) (le : Larger x y) :
    let r := Spec.MBF.Add.align y.m (x.e.toNat - y.e.toNat)
    r.1 ≤ x.m ∧ (x.m = 0 → r.2 = false) := by
  have ea := limits a
  have eb := limits b
  have ord := le.exp
  have zero : x.m = 0 → y.m = 0 := by
    intro z
    rcases a with rfl | ⟨norm,_⟩
    · rcases b with rfl | ⟨_,pos,_⟩
      · rfl
      · simp at ord; omega
    · exact False.elim (norm.nonzero z)
  unfold Spec.MBF.Add.align
  dsimp only
  split
  · simp; exact zero
  refine ⟨?_,fun h => by simp [zero h]⟩
  by_cases same : y.e = x.e
  · simpa [same] using le.man same
  have pow : 2 ≤ 2^(x.e.toNat-y.e.toNat) :=
    Nat.le_self_pow (by omega) _
  have small : y.m / 2^(x.e.toNat-y.e.toNat) ≤ y.m / 2 := Nat.div_le_div_left pow (by decide)
  rcases a with rfl | ⟨norm,_⟩
  · simp at pow
  · cases p <;> simp [Normal, Precision.width] at eb norm <;> omega

theorem sum_valid {b : Nat} {lost : Bool} (a : Storable p x) (bound : b ≤ x.m)
    (zero : x.m = 0 → lost = false) :
    Valid p (Spec.MBF.Add.sum p x.e.toNat x.m b lost) := by
  rcases a with rfl | ⟨norm,pos,hi⟩
  · have eq : b = 0 := Nat.eq_zero_of_le_zero bound
    rw [eq, zero rfl]; left; cases p <;> rfl
  right
  unfold Spec.MBF.Add.sum
  dsimp only
  cases p <;> simp [Precision.width, Normal] at norm ⊢ <;>
    split <;> split <;> simp_all <;> omega

end GWBasic.Proofs.Interactive.Entry.Arithmetic

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Arithmetic
export GWBasic.Proofs.Interactive.Entry.Arithmetic (Larger limits align_bound sum_valid)
end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Arithmetic
