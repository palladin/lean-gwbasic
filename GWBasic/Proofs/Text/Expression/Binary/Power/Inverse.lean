import GWBasic.Proofs.Text.Expression.Binary.Power.Fraction

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec.Power
open Core AArch64 Interactive
open Interactive.Entry (Frame compared get_put get_compared compared_eq compared_ge)
open Kraken.AArch64 (XReg)

variable {x : Binary} {a i m : Nat} {s t : CPU.State} {u v : Word}

namespace Reciprocal

variable {q r : Nat}

/-! One step of binary long division. Comparing the remainder to its complement avoids overflowing a 64-bit register. -/

abbrev writes : List XReg := [.X0,.X17,.X21]

theorem digit (divisor : (s.get .X16).toNat = m) (rem : (s.get .X17).toNat = r)
    (quo : (s.get .X21).toNat = q) (small : q < 2^63) (le : r < m) :
    ∃ t, Frame s t writes ∧ Path 7 textpc%L.reciprocalBit s textpc%L.reciprocalNext t ∧
      (t.get .X17).toNat < m ∧ (t.get .X21).toNat ≤ q*2+1 ∧
      (t.get .X21).toNat * m + (t.get .X17).toNat = (q*m+r)*2 := by
  have bound : m < 2^64 := divisor ▸ (s.get .X16).isLt
  have diff : (s.get .X16 - s.get .X17).toNat = m-r := by
    rw [BitVec.toNat_sub,divisor,rem];omega
  have p := steps% L.reciprocalBit .. L.reciprocalBit_12 from s
  simp only [compared_ge,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    Bool.not_eq_true',decide_eq_false_iff_not,BitVec.le_def,rem,diff] at p
  have double : (s.get .X21 <<< (1:Nat)).toNat = q*2 := by
    rw [BitVec.toNat_shiftLeft,quo,Nat.shiftLeft_eq];omega
  by_cases less : r < m-r
  · rw [ite_eq_left (by omega)] at p
    have path := extendStep p (textstep%L.reciprocalZero _)
    refine ⟨_,?_,path.extend (by decide),?_,?_,?_⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,double,
      BitVec.toNat_shiftLeft,rem,Nat.shiftLeft_eq]
    · omega
    · omega
    · rw [Nat.mul_right_comm q 2 m,Nat.add_mul];omega
  · rw [ite_eq_right (by omega)] at p
    have path := extendStep (extendStep (extendStep p (textstep%L.reciprocalBit_16 _)) (textstep%L.reciprocalBit_20 _)) (textstep%L.reciprocalBit_24 _)
    have put : ((s.get .X21 <<< (1:Nat)) + 1).toNat = q*2+1 := by
      rw [BitVec.toNat_add,double,show (1:Word).toNat = 1 from rfl];omega
    have rest : (s.get .X17 - (s.get .X16 - s.get .X17)).toNat = r*2-m := by
      rw [BitVec.toNat_sub,rem,diff];omega
    refine ⟨_,?_,path,?_,?_,?_⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,
      BitVec.shiftLeft_zero,put,rest]
    · omega
    · exact Nat.le_refl _
    · rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm q 2 m,Nat.add_mul];omega

/-! The dividend is fixed at 2^127. After 64 shifts the remainder is strictly less than the divisor, so X21 is the exact quotient. -/

abbrev regs : List XReg := .X20 :: writes

theorem step (h : (s.get .X20).toNat = i+1) :
    ∃ t, Frame s t [.X20] ∧ (t.get .X20).toNat = i ∧ Path 2 textpc%L.reciprocalNext s
      (if i ≠ 0 then textpc%L.reciprocalBit else textpc%L.reciprocalNext_8) t := by
  have bound := (s.get .X20).isLt
  have v : (s.get .X20 - 1).toNat = i := by
    rw [BitVec.toNat_sub,h,show (1:Word).toNat = 1 from rfl];omega
  have nz : ((s.get .X20 - 1) != 0) = true ↔ i ≠ 0 := by
    rw [bne_iff_ne,ne_eq,←BitVec.toNat_inj,v];rfl
  have p := steps% L.reciprocalNext .. L.reciprocalNext_4 from s
  simp only [get_put,ite_true,nz] at p
  refine ⟨_,Frame.refl.put (by decide),?_,p⟩
  rw [get_put,ite_eq_left rfl,v]

theorem loop (d : (s.get .X16).toNat = m) (rem : (s.get .X17).toNat = r)
    (quo : (s.get .X21).toNat = q) (count : (s.get .X20).toNat = i) (le : r < m)
    (len : i ≤ 64) (small : q < 2^(64-i)) (inv : (q*m+r)*2^i = 2^127) :
    ∃ t, Frame s t regs ∧ (t.get .X21).toNat = 2^127/m ∧ Path (9*i)
      (if i ≠ 0 then textpc%L.reciprocalBit else textpc%L.reciprocalNext_8)
      s textpc%L.reciprocalNext_8 t := by
  induction i generalizing s q r with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at inv
    rw [ite_eq_right (by decide)]
    refine ⟨s,.refl,?_,.refl⟩
    rw [quo];symm;apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul];omega
  | succ i ih =>
    rw [ite_eq_left (by omega)]
    have fits : q < 2^63 := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨u,fu,p,low,bound,eq⟩ := digit d rem quo fits le
    obtain ⟨t,ft,next,path⟩ := step ((congrArg BitVec.toNat (fu.reg .X20 (by decide))).trans count)
    have fr : Frame s t regs := (fu.weaken (by decide)).trans (ft.weaken (by decide))
    have top : (u.get .X21).toNat < 2^(64-i) := by
      rw [show 64-i = 64-(i+1)+1 by omega,Nat.pow_succ]
      omega
    have product : ((u.get .X21).toNat*m+(u.get .X17).toNat)*2^i = 2^127 := by
      rw [eq,Nat.mul_assoc,←Nat.pow_succ'];exact inv
    obtain ⟨v,fv,val,last⟩ := ih (s := t) (by rw [fr.reg _ (by decide),d])
      (by rw [ft.reg _ (by decide)]) (by rw [ft.reg _ (by decide)]) next low (by omega) top product
    exact ⟨v,fr.trans fv,val,((p.add path).add last).extend (by omega)⟩

/-! A unit significand needs only exponent negation. Other reciprocals use the quotient and one further exponent decrement. -/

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
