import GWBasic.Proofs.Interactive.Addition.Align
import GWBasic.Proofs.Interactive.Addition.Same
import GWBasic.Proofs.Interactive.Addition.Difference

/-! Order the operands by absolute value, align them, then select addition or subtraction from their signs. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add
open_packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

variable {y : Magnitude} {other : Bool}

structure Second (s : CPU.State) (x : Magnitude) (neg : Bool) : Prop where
  sign : s.get .X3 = signWord neg
  expo : s.get .X7 = .ofInt 64 x.e
  man : (s.get .X16).toNat = x.m

verify_pc L.sumOrder .. L.sumSwap_32
verify_pc L.sumAligned .. L.sumAligned_4

private theorem combineRun (num : Number p x s) (sign : s.get .X23 = signWord neg)
    (rhs : Second s y other) (a : Storable p x) (b : Storable p y) (le : Larger x y)
    (lo : n+1007 ≤ gas) :
    Done s (exec gas pc%L.sumAlign s) n (Spec.MBF.finish p neg (combine p x y (neg != other))) := by
  obtain ⟨k,rfl⟩ := splitGas gas 324
  obtain ⟨ax,hx,_⟩ := limits a
  obtain ⟨ay,hy,_⟩ := limits b
  have high : (s.get .X14).toNat = x.e.toNat := by rw [num.exponent,expNat ax (by omega)]
  have low : (s.get .X7).toNat = y.e.toNat := by rw [rhs.expo,expNat ay (by omega)]
  obtain ⟨g,t,fuel,run,fr,man,rem⟩ := alignRun high low (Int.toNat_le_toNat le.exp) rhs.man k
  obtain ⟨bound,zero⟩ := align_bound a b le
  obtain ⟨j,rfl⟩ := splitGas g 2
  rw [run]
  scan_pc L.sumAligned .. L.sumAligned_4
  rw [BitVec.shiftLeft_zero]
  let u := compared t .X23 (t.get .X3)
  have same : t.get .X23 = t.get .X3 ↔ neg = other := by
    rw [fr.reg _ (by decide),fr.reg _ (by decide),sign,rhs.sign]
    cases neg <;> cases other <;> decide
  have frame : Frame s u alignRegs := fr.cmp
  unfold combine
  dsimp only
  by_cases eq : neg = other
  · rw [ite_eq_right (by simp [compared_eq,same,eq]),ite_eq_right (by simp [eq])]
    exact (sameRun (s := u) (gas := j) (n := n) (num.frame frame)
      ((frame.reg _ (by decide)).trans sign) a man rem bound zero (by omega)).before frame
  rw [ite_eq_left (by simp [compared_eq,same,eq]),ite_eq_left (by simp [eq])]
  exact (diffRun (s := u) (gas := j) (n := n) (num.frame frame)
    ((frame.reg _ (by decide)).trans sign) a man rem bound (by omega)).before frame

private theorem swap (num : Number p x s) (sign : s.get .X23 = signWord neg)
    (rhs : Second s y other) (a : Storable p x) (b : Storable p y) (le : Larger y x)
    (lo : n+1016 ≤ gas) :
    Done s (exec gas pc%L.sumSwap s) n (Spec.MBF.finish p other (combine p y x (other != neg))) := by
  obtain ⟨j,rfl⟩ := splitGas gas 9
  scan_pc L.sumSwap .. L.sumSwap_32
  refine Done.before (rs := regs) (combineRun (gas := j) (n := n) ?_ ?_ ?_ b a le (by omega)) ?_
  · constructor
    · simp [get_put,num.code]
    · simp [get_put,rhs.expo]
    · simp [get_put,rhs.man]
  · simp [get_put,rhs.sign]
  · constructor
    · simp [get_put,sign]
    · simp [get_put,num.exponent]
    · simp [get_put,num.mantissa]
  · keep_registers

theorem orderRun (left : Second s x neg) (right : Number p y s)
    (sign : s.get .X23 = signWord other) (a : Storable p x) (b : Storable p y)
    (lo : n+1021 ≤ gas) :
    Done s (exec gas pc%L.sumOrder s) n (ordered p x y neg other) := by
  obtain ⟨k,rfl⟩ := splitGas gas 5
  obtain ⟨ax,hx,_⟩ := limits a
  obtain ⟨ay,hy,_⟩ := limits b
  have high : (s.get .X7).toNat = x.e.toNat := by rw [left.expo,expNat ax (by omega)]
  have low : (s.get .X14).toNat = y.e.toNat := by rw [right.exponent,expNat ay (by omega)]
  have eq : s.get .X7 = s.get .X14 ↔ x.e = y.e := by rw [← BitVec.toNat_inj,high,low]; omega
  let u := compared s .X7 (s.get .X14)
  have fr : Frame s u [] := Frame.refl.cmp
  unfold ordered
  scan_pc L.sumOrder .. L.sumOrder_4
  rw [BitVec.shiftLeft_zero]
  by_cases smaller : x.e < y.e
  · rw [ite_eq_left (by simp [compared_ge,BitVec.le_def,high,low]; omega),ite_eq_left (by simp [smaller])]
    exact (combineRun (s := u) (gas := k+3) (n := n) (right.frame fr) sign ⟨left.sign,left.expo,left.man⟩ b a ⟨by omega,by omega⟩ (by omega)).before fr
  rw [ite_eq_right (by simp [compared_ge,BitVec.le_def,high,low]; omega), more (step%L.sumOrder_8 _)]
  by_cases tie : x.e = y.e
  · rw [ite_eq_right (by simp [compared_eq,eq,tie])]
    scan_pc L.sumOrder_12 .. L.sumOrder_16
    rw [BitVec.shiftLeft_zero]
    let t := compared u .X16 (u.get .X17)
    have ft : Frame s t [] := fr.cmp
    by_cases small : x.m < y.m
    · rw [ite_eq_left (by simp [compared_ge,get_compared,BitVec.le_def,left.man,right.mantissa,small]),
        ite_eq_left (by simp [tie,small])]
      exact (combineRun (s := t) (gas := k) (n := n) (right.frame ft) sign ⟨left.sign,left.expo,left.man⟩ b a ⟨by omega,by omega⟩ (by omega)).before ft
    rw [ite_eq_right (by simp [compared_ge,get_compared,BitVec.le_def,left.man,right.mantissa];omega),
      ite_eq_right (by simp [tie,small])]
    exact (swap (s := t) (gas := k) (n := n) (right.frame ft) sign ⟨left.sign,left.expo,left.man⟩ b a ⟨by omega,by omega⟩ (by omega)).before ft
  rw [ite_eq_left (by simp [compared_eq,eq,tie]),ite_eq_right (by simp [tie,smaller])]
  exact (swap (s := u) (gas := k+2) (n := n) (right.frame fr) sign ⟨left.sign,left.expo,left.man⟩ b a ⟨by omega,by omega⟩ (by omega)).before fr

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
