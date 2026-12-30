import GWBasic.Proofs.Interactive.Multiplication.Bounds
import GWBasic.Proofs.Interactive.Addition.Finish

/-! Apply the sign, adjust the guard digit, then use the common storage
rounding and overflow paths. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic.Multiply

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF Spec.MBF.Product
open_packed

variable {s t : CPU.State} {p : Precision} {gas n m e : Nat} {neg other : Bool} {x y : Magnitude}

verify_pc L.productSign .. L.productRound_4

private theorem signs (a : s.get .X3 = signWord neg) (b : s.get .X23 = signWord other)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.productSign s = exec g pc%L.productGuard t ∧
      Frame s t [.X23] ∧ t.get .X23 = signWord (neg != other) := by
  scan_pc L.productSign .. L.productSign_8
  by_cases same : neg = other
  · rw [ite_eq_left (by simp [CPU.State.put,compared_eq,a,b,same])]
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put,signWord,same]
  have ne : signWord other ≠ signWord neg := by
    cases neg <;> cases other <;> first | contradiction | decide
  rw [ite_eq_right (by simp [CPU.State.put,compared_eq,a,b,ne]),more (step%L.productSign_12 _)]
  refine ⟨_,_,by omega,rfl,?_,?_⟩
  · keep_registers
  · simp [get_put,signWord,same]

private theorem guard (man : (s.get .X17).toNat = m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+9) pc%L.productGuard s = exec g pc%L.sumRound t ∧
      Frame s t [.X0,.X17,.X20] ∧ (t.get .X17).toNat = guardBits m := by
  have fits := (s.get .X17).isLt
  have test : s.get .X17 / 16 - s.get .X17 / 16 / 16 * 16 = 9 ↔ m/16%16 = 9 := by
    rw [← BitVec.toNat_inj, mod_msub, BitVec.toNat_udiv, man]; rfl
  scan_pc L.productGuard .. L.productGuard_20
  by_cases nine : m/16%16 = 9
  · rw [ite_eq_right (by simp [compared_eq,get_put]; exact test.mpr nine)]
    scan_pc L.productGuard_24 .. L.productRound_4
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put,get_compared,guardBits,BitVec.toNat_mul,BitVec.toNat_sub,
        BitVec.toNat_udiv,man,nine]
      omega
  rw [ite_eq_left (by simp [compared_eq,get_put]; exact mt test.mp nine)]
  scan_pc L.productRound .. L.productRound_4
  refine ⟨_,_,by omega,rfl,?_,?_⟩
  · keep_registers
  · simp [get_put,get_compared,guardBits,BitVec.toNat_mul,BitVec.toNat_udiv,man,nine]
    omega

theorem finishRun (code : s.get .X15 = widthCode p)
    (a : s.get .X3 = signWord neg) (b : s.get .X23 = signWord other)
    (expo : s.get .X14 = .ofInt 64 x.e) (man : (s.get .X17).toNat = x.m)
    (norm : Normal p x.m) (pos : 0 < x.e) (hi : x.e ≤ 382) (lo : n+85 ≤ gas) :
    Done s (exec gas pc%L.productSign s) n
      (Spec.MBF.finish p (neg != other) ⟨guardBits x.m, x.e⟩) := by
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨g,u,fuel,run,fr,sign⟩ := signs a b j
  obtain ⟨k,rfl⟩ := splitGas g 9
  obtain ⟨g,t,left,go,ft,mag⟩ := guard (s := u) (by rw [fr.reg _ (by decide),man]) k
  have frame : Frame s t [.X0,.X17,.X20,.X23] :=
    (fr.weaken (by decide)).trans (ft.weaken (by decide))
  have num : Number p ⟨guardBits x.m,x.e⟩ t :=
    ⟨(frame.reg _ (by decide)).trans code,(frame.reg _ (by decide)).trans expo,mag⟩
  rw [run,go]
  exact (rounded num ((ft.reg _ (by decide)).trans sign)
    (.inr ⟨guardNormal norm,pos,hi⟩) (by omega)).before frame

end Arithmetic.Multiply
end_images

end GWBasic.Proofs.Interactive.Entry
