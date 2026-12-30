import GWBasic.Proofs.Text.Expression.Binary.Power.Whole

/-! Compare the candidate square against the radicand in two halves. Only equal high words require a low-word comparison. -/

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


structure Radicand (s : CPU.State) (n : Nat) : Prop where
  high : (s.get .X17).toNat = n / 2^64
  low : (s.get .X5).toNat = n % 2^64

theorem Radicand.frame (h : Radicand s n) (fr : Frame s t rs) (hi : XReg.X17 ∉ rs := by decide)
    (lo : XReg.X5 ∉ rs := by decide) : Radicand t n :=
  ⟨by rw [fr.reg _ hi,h.high],by rw [fr.reg _ lo,h.low]⟩

theorem trial (h : Radicand s n) (sum : s.get .X7 + s.get .X19 = v) :
    ∃ t, Frame s t [.X20,.X21] ∧ t.get .X20 = v ∧ Path 8 textpc%L.rootBit s
      (if v.toNat*v.toNat ≤ n then textpc%L.acceptRoot else textpc%L.rejectRoot) t := by
  have p := steps% L.rootBit .. L.rootBit_12 from s
  simp only [compared_ge,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    sum,Bool.not_eq_true',decide_eq_false_iff_not,BitVec.le_def,h.high,highProduct_toNat] at p
  by_cases less : v.toNat*v.toNat/2^64 < n/2^64
  · rw [ite_eq_left (by omega)] at p
    rw [ite_eq_left (by omega)]
    refine ⟨_,?_,?_,p.extend (by decide)⟩
    · keep_registers
    · simp [get_put,get_compared]
  rw [ite_eq_right (by omega)] at p
  have q := extendStep p (textstep%L.rootBit_16 _)
  have different : (CPU.highProduct v v == s.get .X17) = false ↔ v.toNat*v.toNat/2^64 ≠ n/2^64 := by
    rw [beq_eq_false_iff_ne,ne_eq,←BitVec.toNat_inj,highProduct_toNat,h.high]
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,Bool.not_eq_true',different] at q
  by_cases ne : v.toNat*v.toNat/2^64 ≠ n/2^64
  · rw [ite_eq_left ne] at q
    rw [ite_eq_right (by omega)]
    refine ⟨_,?_,?_,q.extend (by decide)⟩
    · keep_registers
    · simp [get_put,get_compared]
  rw [ite_eq_right ne] at q
  have endAt := extendStep (extendStep (extendStep q (textstep%L.rootBit_20 _)) (textstep%L.rootBit_24 _)) (textstep%L.rootBit_28 _)
  simp only [compared_ge,get_compared,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    Bool.not_eq_true',decide_eq_false_iff_not,BitVec.le_def,BitVec.toNat_mul,h.low] at endAt
  by_cases small : v.toNat*v.toNat ≤ n
  · rw [ite_eq_right (by omega)] at endAt
    rw [ite_eq_left small]
    refine ⟨_,?_,?_,endAt⟩
    · keep_registers
    · simp [get_compared,get_put]
  · rw [ite_eq_left (by omega)] at endAt
    rw [ite_eq_right small]
    refine ⟨_,?_,?_,endAt⟩
    · keep_registers
    · simp [get_compared,get_put]

end Root

end GWBasic.Proofs.Text.Expression.Binary.Power
