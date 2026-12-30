import GWBasic.Proofs.Interactive.Division.Integer

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic.IntDivision

open GWBasic.Core GWBasic.AArch64
open Spec.MBF
open_packed

variable {s : CPU.State} {gas n : Nat} {a b : Int16} {rem : Bool}

def operator (rem : Bool) : UInt8 := if rem then 243 else 92

verify_pc L.intDivide .. L.modulo_4
verify_pc L.intByZero

private theorem eqSign (x y : Bool) : signWord x = signWord y ↔ x = y := by
  cases x <;> cases y <;> decide

private theorem nonzero (code : s.get .X15 = 2)
    (am : (s.get .X16).toNat = a.toInt.natAbs) (sa : s.get .X3 = signWord (negative a))
    (bm : (s.get .X17).toNat = b.toInt.natAbs) (sb : s.get .X23 = signWord (negative b))
    (op : s.get .X5 = CPU.widen (operator rem)) (lo : n+22 ≤ gas) :
    Outcome s (exec gas pc%L.divideOperands_8 s) n
      (GWBasic.Proofs.Interactive.Entry.Conversion.integerResult (signOf rem a b) (magnitudeOf rem a b)) := by
  have quotient : (s.get .X16 / s.get .X17).toNat = magnitudeOf false a b := by
    rw [BitVec.toNat_udiv,am,bm]; rfl
  have rest : (s.get .X16 - s.get .X16 / s.get .X17 * s.get .X17).toNat =
      magnitudeOf true a b := by rw [mod_msub,am,bm]; rfl
  obtain ⟨k,rfl⟩ := splitGas gas 9
  have finishResult {g t} (fr : Frame s t [.X20,.X17,.X23]) (fuel : n+13 ≤ g)
      (mag : (t.get .X17).toNat = magnitudeOf rem a b)
      (sg : t.get .X23 = signWord (signOf rem a b)) :
      Outcome s (exec g pc%L.quotientReady t) n
        (GWBasic.Proofs.Interactive.Entry.Conversion.integerResult (signOf rem a b) (magnitudeOf rem a b)) :=
    (checked ((fr.reg _ (by decide)).trans code) mag sg fuel).before fr
  scan_pc L.divideOperands_8 .. L.divideOperands_16
  cases rem with
  | true =>
    rw [ite_eq_left (by simp only [compared_eq,get_put,reduceCtorEq,ite_false,op]; decide)]
    scan_pc L.modulo .. L.modulo_4
    refine finishResult ?_ (by omega) ?_ ?_
    · keep_registers
    · simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false]; exact rest
    · simp [get_put,get_compared,sa,signOf]
  | false =>
    rw [ite_eq_right (by simp only [compared_eq,get_put,reduceCtorEq,ite_false,op]; decide)]
    scan_pc L.divideOperands_20 .. L.divideOperands_32
    have eq (m : CPU.State) : (m.put .X23 0).equal = m.equal := rfl
    simp only [eq,get_put,get_compared,ite_true,reduceCtorEq,ite_false,compared_eq,
      BitVec.shiftLeft_zero,sa,sb,beq_iff_eq,eqSign]
    by_cases same : negative a = negative b
    · rw [ite_eq_left same]
      refine finishResult ?_ (by omega) ?_ ?_
      · keep_registers
      · simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false]; exact quotient
      · simp [get_put,signOf,same,signWord]
    rw [ite_eq_right same]
    scan_pc L.divideOperands_36 .. L.divideOperands_40
    refine finishResult ?_ (by omega) ?_ ?_
    · keep_registers
    · simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false]; exact quotient
    · simp [get_put,signOf,signWord,same]

theorem compute (am : (s.get .X16).toNat = a.toInt.natAbs) (sa : s.get .X3 = signWord (negative a))
    (rhs : Holds s (.integer b)) (op : s.get .X5 = CPU.widen (operator rem))
    (lo : n+68 ≤ gas) :
    Outcome s (exec gas pc%L.divideOperands s) n (if b = 0 then Spec.divZero .single (negative a)
      else GWBasic.Proofs.Interactive.Entry.Conversion.integerResult (signOf rem a b) (magnitudeOf rem a b)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 3
  have test : (s.get .X17 == 0) = true ↔ b = 0 := by
    rw [beq_iff_eq,eqZero,rhs.2.2,← Int16.toInt_inj]
    simp
  scan_pc L.divideOperands .. L.divideOperands_4
  rw [compared_eq]
  have fr : Frame s (compared s .X17 0) [] := Frame.refl.cmp
  by_cases zero : b = 0
  · rw [ite_eq_left zero,ite_eq_left (test.mpr zero),more (step%L.intByZero _)]
    let t := (compared s .X17 0).put .X15 4
    have ft : Frame s t [.X15] := (fr.weaken (by decide)).put (by decide)
    exact (byZero (p := .single) (s := t) (by simp [t,get_put,widthCode])
      ((ft.reg _ (by decide)).trans sa) (by omega : n+65 ≤ k)).before ft
  rw [ite_eq_right zero,ite_eq_right (mt test.mp zero)]
  exact (nonzero (s := compared s .X17 0) rhs.2.1 am sa rhs.2.2 rhs.1 op
    (by omega : n+22 ≤ k+1)).before fr

end Arithmetic.IntDivision
end_images

end GWBasic.Proofs.Interactive.Entry
