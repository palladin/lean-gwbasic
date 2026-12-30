import GWBasic.Proofs.Interactive.Addition.Finish
import GWBasic.Proofs.Interactive.Addition.Bounds

/-! Install a sticky low bit exactly when alignment discarded a nonzero remainder. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add
open_packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

verify_pc L.sumSticky .. L.sumSticky_36

private theorem sticky {m : Nat} {lost : Bool} (man : (s.get .X20).toNat = m)
    (rem : (s.get .X21 != 0) = lost) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+10) pc%L.sumSticky s = exec g pc%L.sumRound t ∧
      Frame s t [.X0,.X17,.X22] ∧ (t.get .X17).toNat = if lost && m%2 == 0 then m+1 else m := by
  subst lost
  scan_pc L.sumSticky .. L.sumSticky_8
  by_cases nz : s.get .X21 = 0#64
  · rw [ite_eq_left (by simp [compared_eq,get_put,nz])]
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put,get_compared,nz,man]
  rw [ite_eq_right (by simp [compared_eq,get_put,nz])]
  scan_pc L.sumSticky_12 .. L.sumSticky_28
  have eq : s.get .X20 - s.get .X20 / 2 * 2 = 0 ↔ m%2 = 0 := by
    rw [← BitVec.toNat_inj, mod_msub, man]; rfl
  by_cases even : m%2 = 0
  · rw [ite_eq_right (by simp [compared_eq, get_put, get_compared]; exact eq.mpr even)]
    scan_pc L.sumSticky_32 .. L.sumSticky_36
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · have := (s.get .X20).isLt
      simp [get_put,get_compared,nz,man,even,BitVec.toNat_add]; omega
  rw [ite_eq_left (by simp [compared_eq,get_put,get_compared]; exact mt eq.mp even)]
  refine ⟨_,_,by omega,rfl,?_,?_⟩
  · keep_registers
  · simp [get_put,get_compared,even,man]

def total (p : Precision) (e m : Nat) : Magnitude :=
  if m ≥ 2^(p.width+8) then ⟨m/2, (e:Int)+1⟩ else ⟨m,e⟩

theorem stickyRun {e a b : Nat} {lost : Bool} (code : s.get .X15 = widthCode p)
    (sign : s.get .X23 = signWord neg) (rem : (s.get .X21 != 0) = lost)
    (man : (s.get .X20).toNat = (total p e (a+b)).m)
    (expo : s.get .X14 = .ofInt 64 (total p e (a+b)).e)
    (valid : Valid p (Spec.MBF.Add.sum p e a b lost)) (lo : n+82 ≤ gas) :
    Done s (exec gas pc%L.sumSticky s) n (Spec.MBF.finish p neg (Spec.MBF.Add.sum p e a b lost)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 10
  obtain ⟨g,t,fuel,run,fr,mag⟩ := sticky man rem k
  rw [run]
  have num : Number p (Spec.MBF.Add.sum p e a b lost) t := by
    refine ⟨(fr.reg _ (by decide)).trans code, ?_, ?_⟩
    · rw [fr.reg _ (by decide), expo]; unfold Spec.MBF.Add.sum total; dsimp; split <;> rfl
    · rw [mag]; unfold Spec.MBF.Add.sum total; dsimp; split <;> rfl
  exact (rounded num ((fr.reg _ (by decide)).trans sign) valid (by omega)).before fr

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
