import GWBasic.Proofs.Text.Expression.Binary.Power.Conclusion

/-! Signed underflow, unsigned overflow and the representable range of a single-precision power. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec (Value Evaluation)
open Spec.Power
variable {x y : Binary} {a b i j n m : Nat}

open Core AArch64 Interactive
open Control.Path (exec)
open Control.Path renaming more → silent
open Interactive.Entry (Frame compared get_put get_compared compared_eq compared_ge compared_lt tested_eq get_tested splitGas)
open Kraken.AArch64 (XReg)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {u v : Word} {rs : List XReg}

open Spec.MBF (Magnitude largest)
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
variable {neg : Bool}

open Interactive.Entry.Arithmetic (regs)
variable {ans : Evaluation Value}


theorem scale (hx : Fits (2^40+1) x) (h : Acc s x) (tag : s.get .X15 = 4)
    (sign : s.get .X23 = signWord neg) :
    Concludes 10 textpc%L.powerScale s (toSingle neg x) := by
  have expo : exp x + 129 = BitVec.ofInt 64 (x.e+129) := by
    rw [exp,BitVec.ofInt_add];rfl
  have int : (exp x + 129).toInt = x.e+129 := by
    obtain ⟨_,l,r⟩ := hx
    rw [expo,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  have p := steps% L.powerScale .. L.powerScale_8 from s
  simp only [compared_lt,get_put,ite_true,h.e,int,show (1:Word).toInt = 1 from rfl,decide_eq_true_eq] at p
  rw [single hx.normal]
  by_cases lo : x.e+129 < 1
  · rw [ite_eq_left lo] at p ⊢
    refine ⟨_,_,?_,p.extend (by decide),.zero ?_⟩
    · keep_registers
    simp [get_put,get_compared,tag]
  rw [ite_eq_right lo] at p ⊢
  have q := extendStep (extendStep p (textstep%L.powerScale_12 _)) (textstep%L.powerScale_16 _)
  have cond : ¬ (256:Word) ≤ exp x + 129 ↔ x.e+129 < 256 := by
    rw [BitVec.le_def,expo,BitVec.toNat_ofInt,show (256:Word).toNat = 256 from rfl]
    have := hx.upper
    omega
  simp only [compared_ge,get_compared,get_put,ite_true,Bool.not_eq_true',decide_eq_false_iff_not,cond] at q
  by_cases hi : x.e+129 < 256
  · rw [ite_eq_left hi] at q ⊢
    let t := compared (compared (s.put .X14 (exp x + 129)) .X14 1) .X14 256
    have fr : Frame s t [.X14] := by unfold t;keep_registers
    obtain ⟨z,f,val,r⟩ := truncate hx (h.frame fr) ((fr.reg _ (by decide)).trans tag)
      (by simp [t,get_put,get_compared];exact expo) ((fr.reg _ (by decide)).trans sign) (by omega) hi
    have path := q.add r
    exact ⟨_,_,(fr.weaken (by decide)).trans (f.weaken (by decide)),path,.ok val⟩
  rw [ite_eq_right hi] at q ⊢
  have r := extendStep (extendStep q (textstep%L.powerScale_20 _)) (textstep%L.powerScale_24 _)
  refine ⟨_,_,?_,r.extend (by decide),.warn ?_ ?_⟩
  · keep_registers
  all_goals simp [get_put,get_compared,tag,signWord]

theorem finishReal (hx : Fits (2^40) x) (h : Acc s x) {inv : Bool} (flag : s.get .X3 = signWord inv)
    (sign : s.get .X23 = signWord neg) :
    Concludes 597 textpc%L.powerReady_8 s (toSingle neg (if inv then reciprocal x else x)) := by
  obtain ⟨t,fr,ans,fit,tag,p⟩ := restore hx h flag
  exact (scale fit ans tag ((fr.reg _ (by decide)).trans sign)).before fr p (by decide)

end GWBasic.Proofs.Text.Expression.Binary.Power
