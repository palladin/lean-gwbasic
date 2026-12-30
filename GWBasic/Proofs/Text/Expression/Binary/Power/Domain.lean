import GWBasic.Proofs.Text.Expression.Binary.Power.Base

/-! A negative base rejects a nonzero fraction and also a nonzero exponent whose magnitude is less than one. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.MBF (magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {p count bits : Nat} {base acc : Spec.Power.Binary} {rs : List XReg}
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}
open Spec.MBF (Magnitude)
variable {v : Magnitude}


def denied (x y : Value) :=
  x.negative && ((magnitude y).e < 129 || lowBits (magnitude y) != 0)

def branch (x y : Value) : Int64 :=
  if denied x y then textpc%L.powerIllegal else textpc%L.powerBase

theorem domain (ok : Storable .single (magnitude y)) (nz : (magnitude y).m ≠ 0)
    (parts : Parts s (magnitude y)) (sign : s.get .X23 = signWord x.negative) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.powerSignCheck_4 s (branch x y) t := by
  have p := Path.step (textstep%L.powerSignCheck_4 s)
  rw [sign] at p
  unfold branch denied
  cases sg : x.negative
  · rw [sg] at p
    exact ⟨_,.refl,p.extend (by decide)⟩
  rw [sg] at p
  have q := extendStep p (textstep%L.powerSignCheck_8 _)
  have cond : (s.get .X3 != 0) = true ↔ lowBits (magnitude y) ≠ 0 := by
    rw [bne_iff_ne,ne_eq,←BitVec.toNat_inj,parts.bits];rfl
  simp only [cond] at q
  by_cases z : lowBits (magnitude y) = 0
  · rw [ite_eq_right (fun k => k z)] at q
    have r := extendStep (extendStep q (textstep%L.powerSignCheck_12 _)) (textstep%L.powerSignCheck_16 _)
    have pos := (bounds ok nz).2.2.1
    have ge : (129:Word) ≤ s.get .X14 ↔ 129 ≤ (magnitude y).e := by
      rw [BitVec.le_def,parts.exponent,show (129:Word).toNat = 129 from rfl];omega
    simp only [compared_ge,decide_eq_true_eq,ge] at r
    simp only [z,bne_self_eq_false,Bool.or_false,Bool.true_and,decide_eq_true_eq]
    by_cases small : (magnitude y).e < 129
    · rw [ite_eq_right (by omega : ¬129 ≤ (magnitude y).e)] at r
      rw [ite_eq_left small]
      exact ⟨_,.cmp .refl,r⟩
    rw [ite_eq_left (by omega : 129 ≤ (magnitude y).e)] at r
    rw [ite_eq_right small]
    exact ⟨_,.cmp .refl,r⟩
  rw [ite_eq_left z] at q
  simp only [bne_iff_ne.mpr z,Bool.or_true,Bool.true_and,ite_true]
  exact ⟨_,.refl,q.extend (by decide)⟩

theorem realSpec (zero : (magnitude x).m = 0 → x.negative = false) :
    real x y =
      if (magnitude y).m = 0 then .ok (Value.fromInteger .single 1)
      else if denied x y then .error .illegal else compute x y := by
  let good := answer (factorOf (magnitude x)) (clipped (magnitude y)) (lowBits (magnitude y))
    (x.negative && natural (magnitude y) % 2 == 1) y.negative
  let z : Evaluation Value := if y.negative then Spec.divZero .single false else .ok (.zero .single)
  change (if (magnitude y).m == 0 then .ok (Value.fromInteger .single 1)
    else if (magnitude x).m == 0 then z else if denied x y then .error .illegal else good) =
    (if (magnitude y).m = 0 then .ok (Value.fromInteger .single 1)
    else if denied x y then .error .illegal else if (magnitude x).m == 0 then z else good)
  simp only [beq_iff_eq]
  by_cases a : (magnitude x).m = 0
  · have off : denied x y = false := by rw [denied,zero a];rfl
    simp only [off,Bool.false_eq_true,ite_false]
  simp only [ite_eq_right a]

end GWBasic.Proofs.Text.Expression.Binary.Power
