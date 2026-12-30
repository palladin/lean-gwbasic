import GWBasic.Proofs.Interactive.Addition.Normalize

/-! Subtraction of aligned magnitudes, including the guard-byte correction. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add
open_packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

verify_pc L.sumDifference .. L.sumSubtract_52

private abbrev work : List XReg := [.X0,.X17,.X20]

private def corrected (m : Nat) :=
  if 128 ≤ m % 512 && m % 512 < 192 && m % 32 != 0 then m - 128 else m

private theorem correct {a b : Nat} (left : (s.get .X17).toNat = a)
    (right : (s.get .X20).toNat = b) (bound : b ≤ a) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+14) pc%L.sumSubtract s = exec g pc%L.sumNormalize t ∧
      Frame s t work ∧ (t.get .X17).toNat = corrected (a-b) := by
  let m := s.get .X17 - s.get .X20
  have mag : m.toNat = a-b := by
    have := (s.get .X17).isLt
    unfold m; rw [BitVec.toNat_sub, left, right]; omega
  scan_pc L.sumSubtract .. L.sumSubtract_20
  simp only [get_put, ite_true, ite_false, reduceCtorEq, BitVec.shiftLeft_zero]
  by_cases low : (a-b)%512 < 128
  · rw [ite_eq_left (by simp [compared_ge, get_put, BitVec.le_def, mag, ← show m = s.get .X17 - s.get .X20 from rfl]; omega)]
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put, get_compared, corrected, Nat.not_le.mpr low, ← show m = s.get .X17 - s.get .X20 from rfl, mag]
  rw [ite_eq_right (by simp [compared_ge, get_put, BitVec.le_def, mag, ← show m = s.get .X17 - s.get .X20 from rfl]; omega)]
  scan_pc L.sumSubtract_24 .. L.sumSubtract_28
  by_cases high : 192 ≤ (a-b)%512
  · rw [ite_eq_left (by simp [compared_ge, get_compared, get_put, BitVec.le_def]; omega)]
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put, get_compared, corrected, Nat.not_lt.mpr high, ← show m = s.get .X17 - s.get .X20 from rfl, mag]
  rw [ite_eq_right (by simp [compared_ge, get_compared, get_put, BitVec.le_def]; omega)]
  scan_pc L.sumSubtract_32 .. L.sumSubtract_48
  by_cases multiple : (a-b)%32 = 0
  · rw [ite_eq_left (by simp [compared_eq, get_put, get_compared, ← show m = s.get .X17 - s.get .X20 from rfl]; rw [← BitVec.toNat_inj,mod_msub,mag]; exact multiple)]
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put, get_compared, corrected, multiple, ← show m = s.get .X17 - s.get .X20 from rfl, mag]
  rw [ite_eq_right (by simp [compared_eq, get_put, get_compared, ← show m = s.get .X17 - s.get .X20 from rfl]; rw [← BitVec.toNat_inj,mod_msub,mag]; exact multiple),
    more (step%L.sumSubtract_52 _)]
  refine ⟨_,_,by omega,rfl,?_,?_⟩
  · keep_registers
  · simp only [get_compared,get_put,ite_true,reduceCtorEq,ite_false]
    change (m-128).toNat = _
    have := m.isLt
    simp [corrected, Nat.le_of_not_gt low, Nat.lt_of_not_ge high, multiple, BitVec.toNat_sub, mag]
    omega

private theorem subtract {a b : Nat} {lost : Bool} (left : (s.get .X17).toNat = a)
    (right : (s.get .X20).toNat = b) (rem : (s.get .X21 != 0) = lost)
    (bound : b ≤ a) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+19) pc%L.sumDifference s = exec g pc%L.sumNormalize t ∧
      Frame s t work ∧ (t.get .X17).toNat = difference a b lost := by
  subst lost
  have go {s' : CPU.State} {j} (fr : Frame s s' []) (lo : gas ≤ j)
      (test : (b < 128 || (b == 128 && !(s.get .X21 != 0))) = false) :
      ∃ g t, gas ≤ g ∧ exec (j+14) pc%L.sumSubtract s' = exec g pc%L.sumNormalize t ∧
        Frame s t work ∧ (t.get .X17).toNat = difference a b (s.get .X21 != 0) := by
    obtain ⟨g,t,fuel,run,ft,mag⟩ := correct (s := s') (a := a) (b := b)
      (by rw [fr.reg _ (by decide),left]) (by rw [fr.reg _ (by decide),right]) bound j
    rw [difference, ite_eq_right (by rw [test]; decide)]
    exact ⟨g,t,by omega,run,(fr.weaken (by decide)).trans ft,mag⟩
  scan_pc L.sumDifference .. L.sumDifference_4
  by_cases small : b < 128
  · rw [ite_eq_left (by simp [compared_ge, BitVec.le_def, right, small])]
    exact ⟨_,_,by omega,rfl,Frame.refl.cmp,by simp [difference,small,get_compared,left]⟩
  rw [ite_eq_right (by simp [compared_ge, BitVec.le_def,right,small]), more (step%L.sumDifference_8 _)]
  have eq : s.get .X20 = 128#64 ↔ b = 128 := by rw [← BitVec.toNat_inj,right]; rfl
  by_cases atHalf : b = 128
  · rw [ite_eq_right (by simp [compared_eq,eq,atHalf])]
    scan_pc L.sumDifference_12 .. L.sumDifference_16
    by_cases exactHalf : s.get .X21 = 0#64
    · rw [ite_eq_left (by simp [compared_eq,get_compared,exactHalf])]
      exact ⟨_,_,by omega,rfl,Frame.refl.cmp.cmp,by simp [difference,atHalf,exactHalf,get_compared,left]⟩
    rw [ite_eq_right (by simp [compared_eq,get_compared,exactHalf])]
    exact go Frame.refl.cmp.cmp (by omega) (by simp [small,exactHalf])
  rw [ite_eq_left (by simp [compared_eq,eq,atHalf])]
  exact go Frame.refl.cmp (by omega) (by simp [small,atHalf])

theorem diffRun {b : Nat} {lost : Bool} (num : Number p x s) (sign : s.get .X23 = signWord neg)
    (ok : Storable p x) (right : (s.get .X20).toNat = b) (rem : (s.get .X21 != 0) = lost)
    (bound : b ≤ x.m) (lo : n+681 ≤ gas) :
    Done s (exec gas pc%L.sumDifference s) n
      (Spec.MBF.finish p neg (normalize p 64 x.e.toNat (difference x.m b lost))) := by
  obtain ⟨k,rfl⟩ := splitGas gas 19
  obtain ⟨g,t,fuel,run,fr,man⟩ := subtract num.mantissa right rem bound k
  rw [run]
  have info : 0 ≤ x.e ∧ x.e ≤ 255 ∧ x.m < 2^(p.width+8) := by
    rcases ok with rfl | ⟨norm,pos,hi⟩
    · cases p <;> decide
    · exact ⟨by omega,hi,norm.2⟩
  have fit : difference x.m b lost < 2^(p.width+8) := by
    unfold difference; split
    · exact info.2.2
    · dsimp; split <;> omega
  exact (normalizeRun ((fr.reg _ (by decide)).trans num.code) ((fr.reg _ (by decide)).trans sign)
    (by rw [fr.reg _ (by decide),num.exponent,expNat info.1 (by omega)])
    man (by omega) fit (by omega)).before fr

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
