import GWBasic.Proofs.Text.Expression.Binary.Gate

/-! Check the actual width tags of the two operands. A mixed pair transfers to the type-error handler. -/

namespace GWBasic.Proofs.Text.Expression

namespace Binary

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


def isString : Datum → Bool
  | .str _ => true
  | .num _ => false

def typePC (left right : Datum) : Int64 :=
  if isString left then
    if !isString right then textpc%L.typeMismatch else textpc%L.stringLeft_8
  else
    if isString right then textpc%L.typeMismatch else textpc%L.reduceTyped_32

theorem leftTag (val : Returned s d left) : (s.get .X15 == 1) = isString left := by
  cases val with
  | str tag _ => rw [tag];rfl
  | @num v val => rw [val.width_eq];cases v.kind <;> rfl

theorem rightTag (val : Right a n s d right) : (s.get .X5 == 1) = isString right := by
  cases val with
  | str tag _ _ => rw [tag];rfl
  | @num v val => rw [val.code];cases v.kind <;> rfl

theorem types (lhs : Returned s d left) (rhs : Right a n s d right) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.reduceTyped_16 s (typePC left right) t := by
  let c := compared s .X15 1
  let t := compared c .X5 1
  have x : c.equal = isString left := leftTag lhs
  have y : t.equal = isString right := rightTag (s := s) rhs
  have first := (Path.step (textstep%L.reduceTyped_16 s)).add
    (Path.step (textstep%L.reduceTyped_20 c))
  refine ⟨t,Frame.refl.cmp.cmp,?_⟩
  rw [x] at first
  rw [typePC]
  split
  · rename_i string
    rw [ite_eq_left string] at first
    have path := (first.add (Path.step (textstep%L.stringLeft c))).add (Path.step (textstep%L.stringLeft_4 t))
    rw [y] at path
    exact path
  · rename_i num
    rw [ite_eq_right num] at first
    have path := (first.add (Path.step (textstep%L.reduceTyped_24 c))).add
      (Path.step (textstep%L.reduceTyped_28 t))
    rw [y] at path
    exact path

end Binary

end GWBasic.Proofs.Text.Expression
