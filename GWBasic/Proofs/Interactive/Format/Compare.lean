import GWBasic.Proofs.Interactive.Format.Nearest

/-! Compare the biased exponents first and break ties with the full
significands. X6 and X8 hold the current endpoint. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

verify_pc L.upperTest .. L.upperTest_16
verify_pc L.lowerTest .. L.lowerTest_16

structure Endpoint (bound : Magnitude) (s : CPU.State) : Prop where
  exp : (s.get .X6).toNat = bound.e.toNat
  val : (s.get .X8).toNat = bound.m

theorem Endpoint.frame {b rs} (h : Endpoint b s) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X6,.X8], r ∉ rs := by decide) : Endpoint b t :=
  ⟨by rw [fr.reg _ (keep _ (by decide)), h.exp], by rw [fr.reg _ (keep _ (by decide)), h.val]⟩

private theorem eqExp {a b : Word} {u v : Int} (ea : a.toNat = u.toNat) (eb : b.toNat = v.toNat)
    (lo : 0 ≤ u) (hi : 0 ≤ v) : a = b ↔ u = v := by
  rw [← BitVec.toNat_inj, ea, eb]; omega

theorem upperTest (regs : Number p x s) (test : Endpoint (upper p) s)
    (lo : 0 < x.e) (hi : x.e ≤ 255) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+5) pc%L.upperTest s =
      segment g (if greater x (upper p) then pc%L.scaleDown else pc%L.upperDone) t ∧ Frame s t [] := by
  have limits := limits p
  have exp := exponent_nat regs (by omega) hi
  have eq := eqExp exp test.exp (by omega) (by omega)
  scan_segment L.upperTest .. L.upperTest_4
  by_cases lt : x.e < (upper p).e
  · rw [ite_eq_left (by simp [compared_ge, BitVec.le_def, exp, test.exp]; omega),
      ite_eq_right (by rw [above]; omega)]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp⟩
  rw [ite_eq_right (by simp [compared_ge, BitVec.le_def, exp, test.exp]; omega), internal (step%L.upperTest_8 _)]
  by_cases ne : x.e ≠ (upper p).e
  · rw [ite_eq_left (by simp [compared_eq, eq, ne]),
      ite_eq_left (by rw [above]; omega)]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp⟩
  rw [ite_eq_right (by simp [compared_eq, eq, Decidable.byContradiction ne])]
  scan_segment L.upperTest_12 .. L.upperTest_16
  by_cases m : x.m ≤ (upper p).m
  · rw [ite_eq_left (by simp [compared_ge, BitVec.le_def, get_compared, regs.mantissa, test.val, m]),
      ite_eq_right (by rw [above]; omega)]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp.cmp⟩
  · rw [ite_eq_right (by simp [compared_ge, BitVec.le_def, get_compared, regs.mantissa, test.val, m]),
      ite_eq_left (by rw [above]; omega)]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp.cmp⟩

theorem lowerTest (regs : Number p x s) (test : Endpoint (lower p) s)
    (lo : 0 < x.e) (hi : x.e ≤ 255) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+5) pc%L.lowerTest s =
      segment g (if greater (lower p) x then pc%L.scaleUp else pc%L.lowerDone) t ∧ Frame s t [] := by
  have limits := limits p
  have exp := exponent_nat regs (by omega) hi
  have eq := eqExp exp test.exp (by omega) (by omega)
  scan_segment L.lowerTest .. L.lowerTest_4
  by_cases lt : x.e < (lower p).e
  · rw [ite_eq_left (by simp [compared_ge, BitVec.le_def, exp, test.exp]; omega),
      ite_eq_left (by rw [above]; omega)]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp⟩
  rw [ite_eq_right (by simp [compared_ge, BitVec.le_def, exp, test.exp]; omega), internal (step%L.lowerTest_8 _)]
  by_cases ne : x.e ≠ (lower p).e
  · rw [ite_eq_left (by simp [compared_eq, eq, ne]),
      ite_eq_right (by rw [above]; omega)]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp⟩
  rw [ite_eq_right (by simp [compared_eq, eq, Decidable.byContradiction ne])]
  scan_segment L.lowerTest_12 .. L.lowerTest_16
  by_cases m : (lower p).m ≤ x.m
  · rw [ite_eq_left (by simp [compared_ge, BitVec.le_def, get_compared, regs.mantissa, test.val, m]),
      ite_eq_right (by rw [above]; omega)]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp.cmp⟩
  · rw [ite_eq_right (by simp [compared_ge, BitVec.le_def, get_compared, regs.mantissa, test.val, m]),
      ite_eq_left (by rw [above]; omega)]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp.cmp⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
