import GWBasic.Proofs.Text.Expression.Binary.Power.LongDivision

/-! A unit significand needs only exponent negation. Other reciprocals use the quotient and one further exponent decrement. -/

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

namespace Reciprocal
variable {q r : Nat}


abbrev inverseRegs : List XReg := [.X8,.X16,.X17,.X20,.X21,.X0]

theorem divide (hx : Fits a x) (h : s.get .X16 = man x) (den : 2^63 < x.m)
    (start : s.get .X17 = (1:Word) <<< (63:Nat))
    (count : s.get .X20 = 64) (init : s.get .X21 = 0) :
    ∃ t, Frame s t [.X16,.X17,.X20,.X21,.X0] ∧ t.get .X16 = man (reciprocal x) ∧
      Path 577 textpc%L.reciprocalBit s textpc%L.powerScale t := by
  obtain ⟨t,ft,val,p⟩ := loop (m := x.m) (i := 64) (q := 0) (r := 2^63)
    (by rw [h,hx.normal.word]) (by rw [start];rfl) (by rw [init];rfl)
    (by rw [count];rfl) den (by decide) (by decide) (by rw [Nat.zero_mul,Nat.zero_add])
  rw [ite_eq_left (by decide)] at p
  have q := extendStep p (textstep%L.reciprocalNext_8 _)
  refine ⟨_,(ft.weaken (by decide)).put (by decide),?_,q⟩
  rw [get_put,ite_eq_left rfl,←BitVec.toNat_inj,hx.reciprocal.normal.word,val]
  simp [reciprocal,Nat.ne_of_gt den]

theorem inverse (hx : Fits a x) (h : Acc s x) :
    ∃ t, Frame s t inverseRegs ∧ Acc t (reciprocal x) ∧
      Path 585 textpc%L.powerReady_16 s textpc%L.powerScale t := by
  have p := steps% L.powerReady_16 .. L.powerReady_32 from s
  have test : (man x == ((1:Word) <<< (63:Nat))) = true ↔ x.m = 2^63 := by
    rw [beq_iff_eq,←BitVec.toNat_inj,hx.normal.word];rfl
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,h.m,h.e,test] at p
  by_cases eq : x.m = 2^63
  · rw [ite_eq_left eq] at p
    refine ⟨_,?_,⟨?_,?_⟩,p.extend (by decide)⟩
    · keep_registers
    · simp [get_put,get_compared,h.m,man,reciprocal,eq]
    · simp [get_put,get_compared,exp,reciprocal,eq,BitVec.ofInt_neg]
  · rw [ite_eq_right eq] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.powerReady_36 _)) (textstep%L.powerReady_40 _)) (textstep%L.powerReady_44 _)
    have low := hx.normal.1
    let t := (((compared (((s.put .X8 (0-exp x)).put .X17 1).put .X17 (1 <<< (63:Nat)))
      .X16 (1 <<< (63:Nat))).put .X8 ((0-exp x)-1)).put .X20 64).put .X21 0
    have fr : Frame s t [.X8,.X17,.X20,.X21] := by unfold t;keep_registers
    obtain ⟨u,fu,val,r⟩ := divide hx ((fr.reg _ (by decide)).trans h.m) (by omega)
      (by simp [t,get_put,get_compared]) (by simp [t,get_put]) (by simp [t,get_put])
    simp only [get_compared,get_put,reduceCtorEq,ite_true,ite_false] at q
    have path := q.add r
    refine ⟨_,(fr.weaken (by decide)).trans (fu.weaken (by decide)),⟨val,?_⟩,path⟩
    rw [fu.reg _ (by decide)]
    simp [t,get_put,exp,reciprocal,eq,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]

end Reciprocal

end GWBasic.Proofs.Text.Expression.Binary.Power
