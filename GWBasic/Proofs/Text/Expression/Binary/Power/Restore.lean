import GWBasic.Proofs.Text.Expression.Binary.Power.Inverse
import GWBasic.Proofs.Interactive.Packed.Scalar

/-! Restore the single-precision tag and apply the reciprocal exactly for negative exponents. -/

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


open Interactive.Entry.Packed (signWord)

abbrev restoreRegs : List XReg := .X15 :: Reciprocal.inverseRegs

theorem restore (hx : Fits (2^40) x) (h : Acc s x) {neg : Bool} (flag : s.get .X3 = signWord neg) :
    let ans := if neg then reciprocal x else x
    ∃ t, Frame s t restoreRegs ∧ Acc t ans ∧ Fits (2^40+1) ans ∧ t.get .X15 = 4 ∧
      Path 587 textpc%L.powerReady_8 s textpc%L.powerScale t := by
  have p := steps% L.powerReady_8 .. L.powerReady_12 from s
  have fr : Frame s (s.put .X15 4) [.X15] := by keep_registers
  simp only [get_put,reduceCtorEq,ite_false,flag] at p
  cases neg
  · exact ⟨_,fr.weaken (by decide),h.frame fr,hx.mono (by decide),by simp [get_put],
      p.extend (by decide)⟩
  · obtain ⟨t,ft,ans,q⟩ := Reciprocal.inverse hx (h.frame fr)
    refine ⟨t,(fr.weaken (by decide)).trans (ft.weaken (by decide)),ans,hx.reciprocal,?_,p.add q⟩
    rw [ft.reg _ (by decide)];simp [get_put]

end GWBasic.Proofs.Text.Expression.Binary.Power
