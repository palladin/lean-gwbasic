import GWBasic.Proofs.Interactive.Conversion.Integer

/-! The integer conversion uses the same shift-and-round loop as
display. An exponent above the integer range jumps directly to the
overflow diagnostic without entering the loop. -/

namespace GWBasic.Proofs.Interactive.Entry

namespace Scan.Extended.Conversion
export GWBasic.Proofs.Interactive.Entry.Conversion
  (signed integerResult integerCoercion tiny positive large asInt)
end Scan.Extended.Conversion

both_images_in Scan.Extended
namespace Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open_packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

verify_pc L.toInteger .. L.integerZero_8

private theorem prepare (code : s.get .X15 = widthCode p) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) pc%L.toInteger_16 s = exec g pc%L.shiftToUnits t ∧
      Frame s t [.X0,.X15,.X20] ∧ (t.get .X20).toNat = 128+p.width+7 ∧
        t.get .X15 = 2 ∧ t.get .X0 = 2 := by
  scan_pc L.toInteger_16 .. L.toInteger_24
  cases p with
  | single =>
    rw [ite_eq_right (by simp [compared_eq, get_put, code, widthCode])]
    scan_pc L.toInteger_28 .. L.integerShift_4
    rw [more (step%Format.L.nearestShift _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [get_put, Precision.width]
  | double =>
    rw [ite_eq_left (by simp [compared_eq, get_put, code, widthCode])]
    scan_pc L.integerShift .. L.integerShift_4
    rw [more (step%Format.L.nearestShift _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [get_put, get_compared, Precision.width]

private theorem roundInt (num : Number p x s) (valid : Storable p x)
    (sg : s.get .X23 = signWord neg) (lo : 128 ≤ x.e) (hi : x.e < 145) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+327) pc%L.toInteger_16 s = exec g (CPU.returnPC s .X30) t ∧
      Frame s t regs ∧ Stage t (integerResult neg (x.nearest p)) := by
  obtain ⟨g, u, fuel, run, fr, lim, int, two⟩ := prepare num.code (gas+320)
  have size : Format.shifts p x ≤ 63 := by
    cases p <;> simp [Format.shifts, Precision.width] <;> omega
  obtain ⟨k, rfl⟩ : ∃ k, g = k+3+5*Format.shifts p x+2 :=
    ⟨g-(5+5*Format.shifts p x), by omega⟩
  have exp := Format.exponent_nat num (by omega) (by omega)
  have room : x.e ≤ 128+(p.width : Int) := by cases p <;> simp [Precision.width] <;> omega
  obtain ⟨t, done, ft, mag⟩ := Format.nearestCore p (x := x)
    (by rw [fr.reg _ (by decide), exp]) (by rw [fr.reg _ (by decide), num.mantissa]) two lim
    (by omega) room k
  rw [fr.ret] at done
  have prior : Frame s t regs := (fr.weaken (by decide)).trans (ft.weaken (by decide))
  exact ⟨k, t, by omega, run.trans (segment_exec done), prior,
    asInt ((ft.reg _ (by decide)).trans int) mag
      ((ft.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans sg)) (positive valid lo hi)⟩

def Converted (t : CPU.State) (ret dst : Int64) (r : Evaluation Value) : Prop :=
  (dst = ret ∧ Stage t r) ∨ (dst = pc%L.overflow ∧ r = .error .overflow)

theorem toInteger (num : Number p x s) (valid : Storable p x) (sg : s.get .X23 = signWord neg)
    (gas : Nat) :
    ∃ g t pc, gas ≤ g ∧ exec (gas+331) pc%L.toInteger s = exec g pc t ∧ Frame s t regs ∧
      Converted t (CPU.returnPC s .X30) pc (integerResult neg (x.nearest p)) := by
  have hi : x.e ≤ 255 := by
    rcases valid with rfl | ⟨_,_,hi⟩
    · decide
    · exact hi
  have lo := valid.nonnegative
  have exp := Format.exponent_nat num lo hi
  scan_pc L.toInteger .. L.toInteger_4
  by_cases small : x.e < 128
  · rw [ite_eq_left (by simp [compared_ge, BitVec.le_def, exp]; omega), tiny valid small]
    scan_pc L.integerZero .. L.converted
    have result : integerResult neg 0 = .ok (.integer 0) := by cases neg <;> rfl
    simp only [CPU.returnPC, get_put, get_compared, reduceCtorEq, ite_false, result]
    refine ⟨_, _, _, by omega, rfl, ?_, .inl ⟨rfl, .ordinary ⟨?_, ?_, ?_⟩⟩⟩
    · keep_registers
    all_goals simp [get_put, signWord, Value.negative]
  rw [ite_eq_right (by simp [compared_ge, BitVec.le_def, exp]; omega)]
  scan_pc L.toInteger_8 .. L.toInteger_12
  by_cases largeExp : 145 ≤ x.e
  · rw [ite_eq_left (by simp [compared_ge, get_compared, BitVec.le_def, exp]; omega)]
    have value := large valid largeExp
    refine ⟨_, _, _, by omega, rfl, Frame.refl.cmp.cmp, .inr ⟨rfl, ?_⟩⟩
    cases neg <;> simp [integerResult, signed] <;> omega
  · rw [ite_eq_right (by simp [compared_ge, get_compared, BitVec.le_def, exp]; omega)]
    have fr : Frame s (compared (compared s .X14 128) .X14 145) [] := Frame.refl.cmp.cmp
    obtain ⟨g, t, fuel, run, ft, stage⟩ := roundInt (num.frame fr) valid
      ((fr.reg _ (by decide)).trans sg) (by omega) (by omega) gas
    exact ⟨g, t, _, fuel, run, (fr.weaken (by decide)).trans ft, .inl ⟨fr.ret, stage⟩⟩

end Conversion
end_images

end GWBasic.Proofs.Interactive.Entry
