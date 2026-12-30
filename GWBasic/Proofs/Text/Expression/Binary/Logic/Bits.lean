import GWBasic.Proofs.Text.Expression.Binary.Types

/-! The signed 16-bit operands are sign-extended in registers. AND and OR commute with this extension. -/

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

namespace Logic

open Interactive.Entry.Packed (Holds signWord width)
open Interactive.Entry.Scan.Extended.Arithmetic.IntDivision (negative)
variable {l r' : Int16} {isAnd : Bool} {v z : Word}


def bits (l : Int16) : Word := .ofInt 64 l.toInt

def result (isAnd : Bool) (x y : Int16) : Int16 :=
  (if isAnd then x.toUInt16 &&& y.toUInt16 else x.toUInt16 ||| y.toUInt16).toInt16

def combine (isAnd : Bool) (x y : Word) : Word :=
  if isAnd then x &&& y else x ||| y

theorem extended (l : Int16) : bits l = l.toBitVec.signExtend 64 := rfl

theorem combine_eq : combine isAnd (bits l) (bits r') = bits (result isAnd l r') := by
  rw [extended,extended,extended]
  cases isAnd
  · exact BitVec.signExtend_or.symm
  · exact BitVec.signExtend_and.symm

theorem integer (l : Int16) : l.toInt.toInt16 = l := by
  simp

theorem sign (l : Int16) : negative l = true ↔ l.toInt < 0 := by
  simp [negative,Value.negative,Int16.lt_iff_toInt_lt]

theorem signed (mag : v.toNat = l.toInt.natAbs) (sg : z = signWord (negative l)) :
    (if z == 0 then v else 0-v) = bits l := by
  have eq : v = BitVec.ofNat 64 l.toInt.natAbs := by rw [←mag,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [sg,eq,signWord,bits]
  by_cases neg : negative l = true
  · have lt := (sign l).mp neg
    rw [ite_eq_left neg,ite_eq_right (by decide),show l.toInt = -(l.toInt.natAbs : Int) by omega]
    simp [BitVec.ofInt_neg]
  · have le := mt (sign l).mpr neg
    rw [ite_eq_right neg,ite_eq_left (by decide),show l.toInt = (l.toInt.natAbs : Int) by omega]
    simp

end Logic

end Binary

end GWBasic.Proofs.Text.Expression
