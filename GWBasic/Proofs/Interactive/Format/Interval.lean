import GWBasic.Proofs.Interactive.Packed.Round
import GWBasic.Proofs.Interactive.Packed.Divide
import GWBasic.Proofs.Interactive.Packed.Multiply

/-! Termination and range of the two decimal scaling loops. The exponent
alone can grow by only three per multiplication. Counting quarters of
the normalized significand as well gives the needed bound at the
smallest double. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

def upper (p : Precision) := below p p.digits
def lower (p : Precision) := below p (p.digits - 1)

theorem upper_s : upper .single = ⟨2559999744, 152⟩ := by decide +kernel
theorem upper_d : upper .double = ⟨10239999999999999744, 182⟩ := by decide +kernel
theorem lower_s : lower .single = ⟨4095999744, 148⟩ := by decide +kernel
theorem lower_d : lower .double = ⟨16383999999999999744, 178⟩ := by decide +kernel

theorem limits (p : Precision) :
    152 ≤ (upper p).e ∧ (upper p).e ≤ 182 ∧ (lower p).e + 4 = (upper p).e ∧
    (upper p).e ≤ 128 + (p.width : Int) := by
  cases p <;> decide +kernel

theorem above {a b : Magnitude} :
    greater a b = true ↔ a.e > b.e ∨ (a.e = b.e ∧ a.m > b.m) := by
  simp [greater]

def score (p : Precision) (x : Magnitude) : Int :=
  4 * x.e + (x.m / 2^(p.width+5) : Nat) - 4

theorem score_bounds (h : Normal p x.m) :
    4*x.e ≤ score p x ∧ score p x ≤ 4*x.e + 3 := by
  cases p <;> simp [score, Normal, Precision.width] at h ⊢ <;> omega

set_option maxHeartbeats 800000 in
theorem score_step (h : Normal p x.m) :
    score p x + 13 ≤ score p (x.timesTen p) := by
  by_cases large : x.m + x.m/4 ≥ 2^(p.width + 8) <;>
    by_cases rem : x.m % 4 = 0 <;>
    simp only [score, Magnitude.timesTen, large, ite_true, ite_false, bne_iff_ne, ne_eq, rem,
      not_true_eq_false, not_false_eq_true, sticky_one] <;>
    cases p <;> simp [Normal, Precision.width] at h large ⊢ <;> omega

/-- At most 96 extra units in the guard byte can arise from one final
multiplication just below the lower endpoint. -/
def Bounded (p : Precision) (x : Magnitude) : Prop :=
  Normal p x.m ∧ 0 < x.e ∧ x.e ≤ (upper p).e ∧
    (x.e = (upper p).e → x.m ≤ (upper p).m + 96)

theorem Bounded.step (h : Bounded p x) (small : greater (lower p) x = true) :
    Bounded p (x.timesTen p) := by
  obtain ⟨normal, pos, _⟩ := h
  obtain ⟨norm, lo, hi⟩ := mul_normal (x := x) normal
  have limits := limits p
  rw [above] at small
  refine ⟨norm, by omega, by omega, ?_⟩
  intro eq
  have same : x.e = (lower p).e := by omega
  have near : x.m < (lower p).m := by omega
  by_cases large : x.m + x.m/4 ≥ 2^(p.width + 8) <;>
    by_cases rem : x.m % 4 = 0 <;>
    simp only [Magnitude.timesTen, large, ite_true, ite_false, bne_iff_ne, ne_eq, rem,
      not_true_eq_false, not_false_eq_true, sticky_one] at eq ⊢ <;>
    cases p <;> simp only [upper_s, upper_d, lower_s, lower_d, Precision.width] at same near eq large ⊢ <;>
    omega

theorem round_formula (p : Precision) (x : Magnitude) :
    let n := (x.m+128)/256
    x.rounded p false =
      if n ≥ 2^p.width then ⟨n*128, x.e+1⟩ else ⟨n*256, x.e⟩ := by
  rw [Rounding.rounded_spec]
  have eq : x.m / 256 + (if Rounding.up false x.m then 1 else 0) = (x.m+128)/256 := by
    simp [Rounding.up]
    split <;> omega
  rw [eq]

theorem Bounded.round (h : Bounded p x) :
    Bounded p (x.rounded p false) ∧ greater (x.rounded p false) (upper p) = false := by
  obtain ⟨normal, pos, hi, cap⟩ := h
  obtain ⟨norm, le, _⟩ := Rounding.rounded_normal (x := x) normal false
  have result : (x.rounded p false).e ≤ (upper p).e ∧
      ((x.rounded p false).e = (upper p).e → (x.rounded p false).m ≤ (upper p).m) := by
    rw [round_formula]
    cases p <;> simp [upper_s, upper_d, Normal, Precision.width] at normal hi cap ⊢ <;>
      split <;> simp <;> omega
  refine ⟨⟨norm, by omega, result.1, fun eq => Nat.le_trans (result.2 eq) (by omega)⟩, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  rw [above] at bad
  omega

/-- The extra guard byte is shifted down to a single rounding bit.
This is also the convention of CINT and implicit integer conversion. -/
def shifts (p : Precision) (x : Magnitude) :=
  (128 + (p.width : Int) + 7 - x.e).toNat

theorem nearest_eq (le : x.e ≤ 128 + (p.width : Int)) :
    x.nearest p = (x.m / 2^shifts p x + 1) / 2 := by
  let k := (-(x.e - 128 - (p.width : Int))).toNat
  have eq : shifts p x = k + 7 := by unfold shifts k; omega
  rw [Magnitude.nearest]
  have zero : (x.e - 128 - (p.width : Int)).toNat = 0 := by omega
  simp only [zero, Nat.shiftLeft_zero, Nat.shiftRight_eq_div_pow, eq, Nat.pow_add]
  change (x.m / 2^k + 128) / (128*2) = (x.m / (2^k*128) + 1) / 2
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ (by decide : 0 < 128)]

structure Ready (p : Precision) (x : Magnitude) : Prop where
  normal : Normal p x.m
  lo : greater (lower p) x = false
  hi : greater x (upper p) = false

theorem Ready.range (h : Ready p x) :
    (lower p).e ≤ x.e ∧ x.e ≤ (upper p).e := by
  rcases h with ⟨_, lo, hi⟩
  simp [greater] at lo hi
  omega

theorem Ready.count (h : Ready p x) : 7 ≤ shifts p x ∧ shifts p x ≤ 13 := by
  have := h.range
  cases p <;> simp [shifts, upper_s, upper_d, lower_s, lower_d, Precision.width] at this ⊢ <;> omega

set_option maxHeartbeats 800000 in
theorem Ready.digits (h : Ready p x) :
    10^(p.digits - 1) ≤ x.nearest p ∧ x.nearest p ≤ 10^p.digits := by
  have r := h.range
  rw [nearest_eq (Int.le_trans r.2 (limits p).2.2.2)]
  have possibilities : shifts p x = 7 ∨ shifts p x = 8 ∨ shifts p x = 9 ∨
      shifts p x = 10 ∨ shifts p x = 11 ∨ shifts p x = 12 ∨ shifts p x = 13 := by
    have := h.count
    omega
  obtain ⟨normal, lo, hi⟩ := h
  have bot : x.e = (lower p).e → (lower p).m ≤ x.m := by simp [greater] at lo; omega
  have top : x.e = (upper p).e → x.m ≤ (upper p).m := by simp [greater] at hi; omega
  rcases possibilities with e|e|e|e|e|e|e <;> rw [e] <;> cases p <;>
    simp [shifts, upper_s, upper_d, lower_s, lower_d, Normal, Precision.digits,
      Precision.width] at bot top r normal e ⊢ <;> omega

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
