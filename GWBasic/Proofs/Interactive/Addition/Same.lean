import GWBasic.Proofs.Interactive.Addition.Sticky

/-! The double-precision carry is detected by unsigned wraparound. The top bit is restored after division by two. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add
open_packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

verify_pc L.sumSame .. L.sumCarry

private abbrev writes : List XReg := [.X0,.X14,.X20,.X22]

private theorem restore {w : Word} {m : Nat} (value : w.toNat = m%2^64)
    (lo : 2^64 ≤ m) (hi : m < 2^64 + 2^64) :
    (w/(2:Word) + ((1:Word) <<< (63:Nat))).toNat = m/2 := by
  rw [BitVec.toNat_add, BitVec.toNat_udiv, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (1:Word).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt (by decide : 2^63 < 2^64)]
  change (w.toNat / 2 + 2^63) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by have := w.isLt; omega)]
  have rem : w.toNat = m-2^64 := by rw [value, Nat.mod_eq_sub_mod lo, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem carry {b e : Nat} (num : Number p x s) (expo : (s.get .X14).toNat = e)
    (right : (s.get .X20).toNat = b) (hi : e ≤ 255)
    (fit : x.m < 2^(p.width+8)) (bound : b ≤ x.m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+11) pc%L.sumSame s = exec g pc%L.sumSticky t ∧
      Frame s t writes ∧ (t.get .X20).toNat = (total p e (x.m+b)).m ∧
      t.get .X14 = .ofInt 64 (total p e (x.m+b)).e := by
  have basic : (s.get .X17 + s.get .X20).toNat = (x.m+b)%2^64 := by
    rw [BitVec.toNat_add,num.mantissa,right]
  have exp : s.get .X14 = .ofInt 64 (e:Int) := by
    rw [← BitVec.toNat_inj,expo,expNat (by omega) (by omega)]; simp
  have inc : s.get .X14 + 1 = .ofInt 64 ((e:Int)+1) := by
    rw [← BitVec.toNat_inj,BitVec.toNat_add,expo,expNat (by omega) (by omega)]; simp; omega
  scan_pc L.sumSame .. L.sumSame_8
  cases p with
  | single =>
    rw [ite_eq_left (by simp [compared_eq,get_put,num.code,widthCode])]
    scan_pc L.sumSingle .. L.sumSingle_16
    simp [Precision.width] at fit
    by_cases small : x.m+b < 2^32
    · rw [ite_eq_left (by simp [compared_ge,get_put,get_compared,BitVec.le_def, basic]; omega)]
      refine ⟨_,_,by omega,rfl,?_,?_,?_⟩
      · keep_registers
      · simp [get_put,get_compared,total,Precision.width,Nat.not_le.mpr small,basic]; omega
      · simp [get_put,get_compared,total,Precision.width,Nat.not_le.mpr small]; exact exp
    rw [ite_eq_right (by simp [compared_ge,get_put,get_compared,BitVec.le_def,basic]; omega)]
    scan_pc L.sumSingle_20 .. L.sumCarry
    refine ⟨_,_,by omega,rfl,?_,?_,?_⟩
    · keep_registers
    · simp [get_put,get_compared,total,Precision.width,Nat.le_of_not_gt small,BitVec.toNat_udiv,basic]; omega
    · simp [get_put,get_compared,total,Precision.width,Nat.le_of_not_gt small]; exact inc
  | double =>
    rw [ite_eq_right (by simp [compared_eq,get_put,num.code,widthCode])]
    scan_pc L.sumSame_12 .. L.sumSame_16
    simp [Precision.width] at fit
    by_cases small : x.m+b < 2^64
    · rw [ite_eq_left (by simp [compared_ge,get_put,get_compared,BitVec.le_def,basic,num.mantissa]; omega)]
      refine ⟨_,_,by omega,rfl,?_,?_,?_⟩
      · keep_registers
      · simp [get_put,get_compared,total,Precision.width,Nat.not_le.mpr small,basic]; omega
      · simp [get_put,get_compared,total,Precision.width,Nat.not_le.mpr small]; exact exp
    rw [ite_eq_right (by simp [compared_ge,get_put,get_compared,BitVec.le_def,basic,num.mantissa]; omega)]
    scan_pc L.sumSame_20 .. L.sumSame_36
    rw [more (step%L.sumCarry _)]
    refine ⟨_,_,by omega,rfl,?_,?_,?_⟩
    · keep_registers
    · simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero]
      simp only [total,show Precision.double.width + 8 = 64 from rfl,ge_iff_le, Nat.le_of_not_gt small, ite_true]
      exact restore basic (by omega) (by omega)
    · simp [get_put,get_compared,total,Precision.width,Nat.le_of_not_gt small]; exact inc

theorem sameRun {b : Nat} {lost : Bool} (num : Number p x s) (sign : s.get .X23 = signWord neg)
    (ok : Storable p x) (right : (s.get .X20).toNat = b) (rem : (s.get .X21 != 0) = lost)
    (bound : b ≤ x.m) (zero : x.m = 0 → lost = false) (lo : n+93 ≤ gas) :
    Done s (exec gas pc%L.sumSame s) n
      (Spec.MBF.finish p neg (Spec.MBF.Add.sum p x.e.toNat x.m b lost)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 11
  obtain ⟨pos,hi,fit⟩ := limits ok
  have exp : (s.get .X14).toNat = x.e.toNat := by rw [num.exponent,expNat pos (by omega)]
  obtain ⟨g,t,fuel,run,fr,man,expo⟩ := carry num exp right (by omega) fit bound k
  rw [run]
  exact (stickyRun (gas := g) (n := n) ((fr.reg _ (by decide)).trans num.code)
    ((fr.reg _ (by decide)).trans sign) (by rw [fr.reg _ (by decide),rem]) man expo
    (sum_valid ok bound zero) (by omega)).before fr

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
