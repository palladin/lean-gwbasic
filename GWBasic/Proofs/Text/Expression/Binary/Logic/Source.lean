import GWBasic.Proofs.Text.Expression.Binary.Logic.Calculate

/-! Conversion is left to right. In particular a left operand overflow takes precedence over a string on the right. -/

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


theorem number (x : Value) : (Datum.num x).integer =
    (match x.convert .integer with
     | some (.integer z) => pure z.toInt
     | _ => throw (.basic .overflow) : Spec.Action Int) := by
  rfl

theorem leftString (s : String) (right : Datum) :
    Spec.Expression.apply (operation isAnd) (.str s) right = throw (.basic .typeMismatch) := by
  cases isAnd <;> rfl

theorem leftError (bad : x.convert .integer = none) (right : Datum) :
    Spec.Expression.apply (operation isAnd) (.num x) right = throw (.basic .overflow) := by
  cases isAnd <;> simp only [operation, Bool.false_eq_true, ite_false, ite_true,
    Spec.Expression.apply, number, bad] <;> rfl

theorem rightString (ok : x.convert .integer = some (.integer l)) (s : String) :
    Spec.Expression.apply (operation isAnd) (.num x) (.str s) = throw (.basic .typeMismatch) := by
  cases isAnd <;> simp only [operation, Bool.false_eq_true, ite_false, ite_true,
    Spec.Expression.apply, number, ok] <;> rfl

theorem rightError (ok : x.convert .integer = some (.integer l)) (bad : y.convert .integer = none) :
    Spec.Expression.apply (operation isAnd) (.num x) (.num y) = throw (.basic .overflow) := by
  cases isAnd <;> simp only [operation, Bool.false_eq_true, ite_false, ite_true,
    Spec.Expression.apply, number, ok, bad] <;> rfl

theorem success (ok : x.convert .integer = some (.integer l)) (good : y.convert .integer = some (.integer r')) :
    Spec.Expression.apply (operation isAnd) (.num x) (.num y) =
      pure (.num (.integer (result isAnd l r'))) := by
  cases isAnd <;> simp only [operation, Bool.false_eq_true, ite_false, ite_true,
    Spec.Expression.apply, number, ok, good, result]
  all_goals
    conv => rhs; rw [←integer l,←integer r']
    rfl

end Logic

end Binary

end GWBasic.Proofs.Text.Expression
