import GWBasic.Proofs.Interactive.Division.Zero
import GWBasic.Proofs.Interactive.Conversion.Integer

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic.IntDivision

open GWBasic.Core GWBasic.AArch64
open Spec (Value)
open Spec.MBF
open_packed
open GWBasic.Proofs.Interactive.Entry.Conversion
open GWBasic.Proofs.Interactive.Entry.Scan.Extended.Conversion

variable {s : CPU.State} {gas n : Nat} {neg : Bool} {l r : Value} {a b : Int16} {z : Nat}

def negative (a : Int16) := (Value.integer a).negative

def signOf (rem : Bool) (a b : Int16) : Bool :=
  if rem then negative a else negative a != negative b

def magnitudeOf (rem : Bool) (a b : Int16) : Nat :=
  if rem then a.toInt.natAbs % b.toInt.natAbs else a.toInt.natAbs / b.toInt.natAbs

private theorem asSigned (a : Int16) : signed (negative a) a.toInt.natAbs = a.toInt := by
  simp [negative,Value.negative,signed,Int16.lt_iff_toInt_lt]
  split <;> omega

theorem signs (rem : Bool) (a b : Int16) :
    signed (signOf rem a b) (magnitudeOf rem a b) =
      if rem then a.toInt.tmod b.toInt else a.toInt.tdiv b.toInt := by
  conv => rhs; rw [← asSigned a,← asSigned b]
  unfold signOf magnitudeOf
  cases rem <;> cases negative a <;> cases negative b <;>
    simp [signed,Int.neg_tmod,Int.neg_tdiv,Int.tmod_neg,Int.tdiv_neg,← Int.ofNat_tmod]

theorem resultOf (left : l.convert .integer = some (.integer a))
    (right : r.convert .integer = some (.integer b)) (rem : Bool) :
    Spec.integerDivide rem l r = if b = 0 then Spec.divZero .single (negative a)
      else integerResult (signOf rem a b) (magnitudeOf rem a b) := by
  have bound : magnitudeOf rem a b ≤ 32768 := by
    have := Conversion.intBound a
    unfold magnitudeOf
    split
    · exact Nat.le_trans (Nat.mod_le _ _) this
    · exact Nat.le_trans (Nat.div_le_self _ _) this
  have low : -32768 ≤ signed (signOf rem a b) (magnitudeOf rem a b) := by
    unfold signed; split <;> omega
  rw [Spec.integerDivide,left,right]
  by_cases zero : b = 0
  · subst b; rfl
  simp only [beq_eq_false_iff_ne.mpr zero, Bool.false_eq_true, ite_false,zero,integerResult]
  rw [← signs]
  split <;> split <;> first | rfl | omega

verify_pc L.quotientReady .. L.quotientReady_4

private theorem canonicalZero (code : s.get .X15 = 2) (mag : s.get .X17 = 0)
    (sg : s.get .X23 = signWord neg) (lo : n+13 ≤ gas) :
    Outcome s (exec gas pc%L.quotientReady s) n (.ok (.integer 0)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 13
  rw [more (step%L.quotientReady _)]
  scan_pc L.checkValue .. L.checkValue_4
  rw [ite_eq_right (by simp [compared_eq,get_put,code])]
  scan_pc L.checkValue_8 .. L.checkValue_20
  have fits : ¬32768#64 + signWord neg ≤ 0 := by cases neg <;> decide
  rw [ite_eq_right (by simp only [compared_ge,get_put,get_compared,ite_true,reduceCtorEq,
    ite_false,mag,sg,BitVec.shiftLeft_zero,decide_eq_true_eq]; exact fits)]
  rw [more (step%L.checkValue_24 _)]
  scan_pc L.checkZero .. L.checkZero_4
  rw [ite_eq_right (by simp [compared_eq,get_put,get_compared,mag])]
  scan_pc L.checkZero_8 .. L.checkZero_12
  simp only [CPU.returnPC,get_put,get_compared,ite_true,ite_false,reduceCtorEq]
  change Outcome s (exec (k+1) pc%L.quotientReady_4 _) _ _
  rw [more (step%L.quotientReady_4 _)]
  refine .ok (g := k) (by omega) ?_ ?_ rfl
  · keep_registers
  · simp [Holds, get_put, get_compared,code,mag,Value.negative,signWord]

theorem checked (code : s.get .X15 = 2) (mag : (s.get .X17).toNat = z)
    (sg : s.get .X23 = signWord neg) (lo : n+13 ≤ gas) :
    Outcome s (exec gas pc%L.quotientReady s) n (integerResult neg z) := by
  by_cases zero : z = 0
  · rw [zero] at mag ⊢
    have eq : integerResult neg 0 = .ok (.integer 0) := by cases neg <;> rfl
    rw [eq]
    exact canonicalZero code (eqZero.mpr mag) sg lo
  obtain ⟨k,rfl⟩ := splitGas gas 13
  let m := s.put .X30 pc%L.quotientReady_4
  have link : Frame s m [.X30] := Frame.refl.put (by decide)
  have st := (GWBasic.Proofs.Interactive.Entry.Conversion.asInt code mag sg (by omega)).frame link
  obtain ⟨g,t,left,run,fr,res⟩ := Conversion.checkValue st (k+1)
  have keep : Frame s t Arithmetic.regs := (link.weaken (by decide)).trans (fr.weaken (by decide))
  rw [show CPU.returnPC m .X30 = pc%L.quotientReady_4 by simp [m,CPU.returnPC,get_put]; rfl] at run
  rw [more (step%L.quotientReady _),run]
  simp only [integerResult] at res ⊢
  split
  · rename_i ok
    simp only [ok] at res
    rcases res with h | h
    · contradiction
    cases h with
    | ordinary holds _ =>
      obtain ⟨i,rfl⟩ := splitGas g 1
      change Outcome s (exec (i+1) pc%L.quotientReady_4 t) _ _
      rw [more (step%L.quotientReady_4 _)]
      exact .ok (g := i) (by omega) keep holds rfl
  exact .overflow (g := g) (by omega) keep rfl

end Arithmetic.IntDivision
end_images

end GWBasic.Proofs.Interactive.Entry
