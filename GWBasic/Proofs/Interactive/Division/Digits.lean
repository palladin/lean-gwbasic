import GWBasic.Proofs.Interactive.Addition.Result
import GWBasic.Proofs.Spec.Division

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic.Divide

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {s : CPU.State} {p : Precision} {gas n : Nat}

/-! The quotient in X20 grows by one bit per iteration. The number
of bits still to process is the bit length of X17. -/

variable {a d q budget : Nat}

verify_pc L.divideStart .. L.nextBit_36
verify_pc L.divideSingle

abbrev digitRegs : List XReg := [.X16,.X17,.X20]

private theorem digit (rem : (s.get .X16).toNat = a) (div : (s.get .X17).toNat = d)
    (acc : (s.get .X20).toNat = q) (bound : 2*q+1 < 2^64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.divideBit s = exec g pc%L.nextBit t ∧
      Frame s t [.X16,.X20] ∧ (t.get .X16).toNat = (if a > d then a-d else a) ∧
      (t.get .X20).toNat = (if a > d then 2*q+1 else 2*q) := by
  scan_pc L.divideBit .. L.divideBit_8
  simp only [BitVec.shiftLeft_zero,compared_ge,get_put,reduceCtorEq,ite_false,BitVec.le_def,rem,div,
    decide_eq_true_eq]
  have doubled : (s.get .X20 + s.get .X20).toNat = 2*q := by
    rw [BitVec.toNat_add,acc,Nat.mod_eq_of_lt (by omega)]; omega
  by_cases lt : a > d
  · rw [ite_eq_right (by omega),ite_eq_left lt,ite_eq_left lt]
    scan_pc L.divideBit_12 .. L.divideBit_16
    refine ⟨gas,_,Nat.le_refl _,rfl,?_,?_,?_⟩
    · keep_registers
    · simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero]
      rw [BitVec.toNat_sub,rem,div,show 2^64-d+a = a-d+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    · simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false]
      rw [BitVec.toNat_add,doubled,show (1 : BitVec 64).toNat = 1 by rfl,Nat.mod_eq_of_lt bound]
  rw [ite_eq_left (by omega),ite_eq_right lt,ite_eq_right lt]
  refine ⟨gas+2,_,by omega,rfl,?_,?_,?_⟩
  · keep_registers
  · simp [get_put,get_compared,rem]
  · simp [get_put,get_compared,doubled]

private theorem shift (div : (s.get .X17).toNat = d) (two : s.get .X0 = 2) (gas : Nat) :
    ∃ t, exec (gas+3) pc%L.nextBit s =
      exec gas (if d/2 = 0 then pc%L.nextBit_12 else pc%L.divideBit) t ∧
      Frame s t [.X17] ∧ (t.get .X17).toNat = d/2 := by
  have half : (s.get .X17 / s.get .X0).toNat = d/2 := by rw [BitVec.toNat_udiv,two,div]; rfl
  scan_pc L.nextBit .. L.nextBit_8
  simp only [compared_eq,get_put,ite_true,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,
    eqZero,half,ite_not]
  refine ⟨_,rfl,?_,?_⟩
  · keep_registers
  · simp [get_compared,get_put,half]

theorem digits (rem : (s.get .X16).toNat = a) (div : (s.get .X17).toNat = d)
    (acc : (s.get .X20).toNat = q) (two : s.get .X0 = 2)
    (lo : 2^n ≤ d) (hi : d < 2^(n+1)) (room : (q+1) * 2^(n+1) ≤ 2^64)
    (enough : budget + 8*(n+1) ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.divideBit s = exec g pc%L.nextBit_12 t ∧
      Frame s t digitRegs ∧ (t.get .X20).toNat = divideDigits (n+1) a d q := by
  induction n using Nat.strongRecOn generalizing s a d q gas with
  | ind n ih =>
    rw [Nat.pow_succ] at hi room
    have le : q+1 ≤ (q+1)*2^n := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))
    rw [← Nat.mul_assoc] at room
    obtain ⟨k,rfl⟩ := splitGas gas 5
    obtain ⟨j,u,fuel,run,fr,rm,val⟩ := digit rem div acc (by omega) k
    obtain ⟨i,rfl⟩ := splitGas j 3
    obtain ⟨t,step,ft,half⟩ := shift (s := u) ((congrArg BitVec.toNat (fr.reg .X17 (by decide))).trans div)
      ((fr.reg .X0 (by decide)).trans two) i
    have keep : Frame s t digitRegs := (fr.weaken (by decide)).trans (ft.weaken (by decide))
    rw [run,step,divideDigits]
    rw [← ft.reg .X16 (by decide)] at rm
    rw [← ft.reg .X20 (by decide)] at val
    cases n with
    | zero =>
      rw [ite_eq_left (by simp at hi; omega : d/2 = 0)]
      refine ⟨i,t,by omega,rfl,keep,?_⟩
      split <;> simp_all only [divideDigits,ite_true,ite_false]
    | succ n =>
      have pos : 0 < 2^n := Nat.pow_pos (by decide)
      rw [ite_eq_right (by rw [Nat.pow_succ] at lo; omega : ¬d/2 = 0)]
      have bound : ((if a > d then 2*q+1 else 2*q)+1) * 2^(n+1) ≤ 2^64 := by
        rw [Nat.mul_comm _ 2, Nat.add_mul q 1, Nat.one_mul, Nat.mul_add] at room
        split <;> simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] <;> omega
      obtain ⟨g,w,left,go,fw,answer⟩ := ih n (by omega) rm half val ((keep.reg .X0 (by decide)).trans two)
        (by rw [Nat.pow_succ] at lo; omega) (by omega) bound (by omega : budget + 8*(n+1) ≤ i)
      refine ⟨g,w,left,go,keep.trans fw,?_⟩
      rw [answer]; split <;> rfl

abbrev bitRegs : List XReg := [.X0,.X16,.X17,.X20,.X22]

private theorem threshold (code : s.get .X15 = widthCode p) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) pc%L.nextBit_12 s = exec g pc%L.normalizeQuotient t ∧
      Frame s t bitRegs ∧ t.get .X17 = s.get .X20 ∧ (t.get .X22).toNat = 2^(p.width+7) := by
  scan_pc L.nextBit_12 .. L.nextBit_28
  cases p with
  | single =>
    rw [ite_eq_left (by simp [compared_eq,get_put,code,widthCode])]
    scan_pc L.divideSingle .. L.divideSingle
    refine ⟨_,_,by omega,rfl,?_,?_,?_⟩
    · keep_registers
    all_goals simp [get_put,get_compared,Precision.width]
  | double =>
    rw [ite_eq_right (by simp [compared_eq,get_put,code,widthCode])]
    scan_pc L.nextBit_32 .. L.nextBit_36
    refine ⟨_,_,by omega,rfl,?_,?_,?_⟩
    · keep_registers
    all_goals simp [get_put,get_compared,Precision.width]

theorem bits (rem : (s.get .X16).toNat = a) (div : (s.get .X17).toNat = d)
    (code : s.get .X15 = widthCode p) (normal : Normal p d)
    (enough : budget + 521 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.divideStart s = exec g pc%L.normalizeQuotient t ∧
      Frame s t bitRegs ∧ (t.get .X17).toNat = divideDigits (p.width+8) a d 0 ∧
      (t.get .X22).toNat = 2^(p.width+7) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  let u := (s.put .X20 0).put .X0 2
  have fr : Frame s u [.X20,.X0] := by unfold u; keep_registers
  obtain ⟨k,v,fuel,step,fv,result⟩ := digits (s := u) (n := p.width+7)
    (a := a) (d := d) (q := 0) (gas := j) (budget := budget+7)
    (by simp [u,get_put,rem]) (by simp [u,get_put,div]) (by simp [u,get_put])
    (by simp [u,get_put]) normal.1 normal.2 (by cases p <;> decide)
    (by cases p <;> simp [Precision.width] <;> omega)
  have keep : Frame s v bitRegs := (fr.weaken (by decide)).trans (fv.weaken (by decide))
  obtain ⟨i,rfl⟩ := splitGas k 7
  obtain ⟨g,t,left,run,ft,m,cap⟩ := threshold ((keep.reg _ (by decide)).trans code) i
  scan_pc L.divideStart .. L.divideStart_4
  exact ⟨g,t,by omega,step.trans run,keep.trans ft,(congrArg BitVec.toNat m).trans result,cap⟩

end Arithmetic.Divide
end_images

end GWBasic.Proofs.Interactive.Entry
