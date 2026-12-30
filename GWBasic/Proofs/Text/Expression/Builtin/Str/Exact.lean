import GWBasic.Proofs.Text.Expression.Builtin.Floor.Exact
import GWBasic.Proofs.Interactive.Display.Measure
import GWBasic.Proofs.Interactive.Format.Interval

/-! An integer promoted for STR$ stays exact until its magnitude has seven decimal digits. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

open Interactive.Entry.Packed

/-- An exact, positive integer in a single-precision significand, including its eight guard bits. -/
structure Exact (n : Nat) (x : Magnitude) : Prop where
  lower : 2^31 ≤ x.m
  upper : x.m < 2^32
  lo : 129 ≤ x.e
  hi : x.e ≤ 152
  value : x.m = n * 2^(160 - x.e).toNat

theorem initial (pos : 0 < n) (small : n ≤ 32768) : Exact n (fromNat .single n) := by
  have nz : n ≠ 0 := by omega
  have size := Normalize.size nz (show n < 2^16 by omega)
  have normal := Normalize.normal .single nz (by omega)
  refine ⟨normal.1,normal.2,?_,?_,?_⟩
  · simp [fromNat,nz];omega
  · simp [fromNat,nz];omega
  simp only [fromNat,beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,ite_false,Precision.width,
    show n.log2+1-24 = 0 by omega,Nat.shiftRight_zero,Nat.shiftLeft_eq]
  rw [show (160 - (128 + ((n.log2+1 : Nat) : Int))).toNat = (24-(n.log2+1))+8 by omega,
    Nat.pow_add,←Nat.mul_assoc]

theorem Exact.aligned (h : Exact n x) : x.m % 256 = 0 := by
  have := h.hi
  rw [h.value]
  apply Nat.mod_eq_zero_of_dvd
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (show 8 ≤ (160-x.e).toNat by omega)) _

theorem Exact.rounded (h : Exact n x) : x.rounded .single false = x := by
  have := h.upper
  have same := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.aligned)
  simp [Magnitude.rounded,h.aligned,Precision.width,same,show ¬16777216 ≤ x.m/256 by omega]

theorem Exact.nearest (h : Exact n x) : x.nearest .single = n := by
  have := h.hi
  have d : (160-x.e).toNat = (-(x.e-128-24)).toNat + 8 := by omega
  simp only [Magnitude.nearest,Precision.width,show ((24 : Nat) : Int) = 24 from rfl,show (x.e-128-24).toNat = 0 by omega,Nat.shiftLeft_zero,
    Nat.shiftRight_eq_div_pow,h.value,d,Nat.pow_add]
  rw [Nat.mul_left_comm,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  omega

theorem Exact.exponent (h : Exact n x) (small : n < 1000000) : x.e ≤ 148 := by
  by_cases large : x.e ≤ 148
  · exact large
  have := h.lower
  have le : 2^(160 - x.e).toNat ≤ 2^11 := Nat.pow_le_pow_right (by decide) (by omega)
  have bound := Nat.mul_le_mul_left n le
  rw [←h.value] at bound
  omega

theorem Exact.test (h : Exact n x) :
    greater (below .single 6) x = true ↔ n < 1000000 := by
  have threshold : below .single 6 = ⟨4095999744,148⟩ := by decide +kernel
  rw [threshold]
  by_cases eq : x.e = 148
  · have val := h.value
    rw [eq] at val
    change x.m = n * 4096 at val
    simp [greater,eq];omega
  by_cases lt : x.e < 148
  · have le : 2^13 ≤ 2^(160-x.e).toNat := Nat.pow_le_pow_right (by decide) (by omega)
    have bound := Nat.mul_le_mul_left n le
    rw [←h.value] at bound
    have := h.upper
    simp [greater,lt];omega
  have big : ¬n < 1000000 := fun small => by have := h.exponent small;omega
  simp [greater,lt,big,show (148 : Int) ≠ x.e from Ne.symm eq]

end GWBasic.Proofs.Text.Expression.Builtin.Str
