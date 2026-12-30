import GWBasic.Proofs.Text.Expression.Binary.Power.Prepare

/-! The 64 candidate tests compute exactly the next square root, including the final bit. The exponent is halved in X14. -/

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

namespace Root
open Interactive.Entry.Arithmetic.Multiply (highProduct_toNat)


abbrev rootRegs : List XReg := [.X5,.X17,.X14,.X7,.X19,.X20,.X21]

theorem start (h : Radicand s n) (e : s.get .X14 = exp x) (hx : Fits 128 x) :
    ∃ t, Frame s t [.X7,.X14,.X19] ∧ Radicand t n ∧
      t.get .X14 = exp (root x) ∧ (t.get .X7).toNat = 0 ∧ (t.get .X19).toNat = 2^63 ∧
      Path 4 textpc%L.rootOdd s textpc%L.rootBit t := by
  have p := steps% L.rootOdd .. L.rootOdd_12 from s
  simp only [get_put,ite_true,e,half hx] at p
  refine ⟨_,?_,h.frame (rs := [.X7,.X14,.X19]) ?_,?_,?_,?_,p⟩
  · keep_registers
  · keep_registers
  all_goals simp only [get_put,ite_true,reduceCtorEq,ite_false] <;> rfl

theorem run (hx : Fits 128 x) (rhs : Factor s x) :
    ∃ t, Frame s t rootRegs ∧ Factor t (root x) ∧
      Path 714 textpc%L.powerRoot s textpc%L.rejectRoot_12 t := by
  obtain ⟨u,fu,h,p⟩ := prepare hx.normal rhs
  obtain ⟨v,fv,rad,e,zero,first,q⟩ := start h ((fu.reg _ (by decide)).trans rhs.e) hx
  obtain ⟨t,ft,ans,r⟩ := digits rad zero first (by decide)
  have f : Frame s t rootRegs :=
    ((fu.weaken (by decide)).trans (fv.weaken (by decide))).trans (ft.weaken (by decide))
  have done := extendStep ((p.add q).add r) (textstep%L.rejectRoot_8 _)
  have value : t.get .X7 = man (root x) := by
    rw [←BitVec.toNat_inj,hx.normal.root.word,ans]
    simp only [root,input]
  refine ⟨_,f.put (by decide),⟨?_,?_⟩,done⟩
  · rw [get_put,ite_eq_left rfl,value]
  · rw [get_put,ite_eq_right (by decide),ft.reg _ (by decide),e]

end Root

end GWBasic.Proofs.Text.Expression.Binary.Power
