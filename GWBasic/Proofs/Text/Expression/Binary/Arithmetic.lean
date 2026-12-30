import GWBasic.Proofs.Text.Expression.Binary.Operation
import GWBasic.Proofs.Interactive.Expression.Arithmetic

/-! All arithmetic operators use the same verified reduction with the text image addresses. -/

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


theorem arithmetic (repair : Correction P) (ar : Op) (x y : Value) :
    Operation P textpc%L.numericReduce 1784 (.arithmetic ar) (.num x) (.num y) := by
  intro w shadow env r loc lines last dst st a n xs s m gas pending k h lhs rhs tag _ enough cont
  cases lhs.result with
  | num l =>
    cases rhs with
    | num r =>
      have out := Interactive.Entry.Scan.Extended.Flow.Expression.numericReduce (op := ar) l r tag enough
      rw [show Spec.Expression.apply (.arithmetic ar) (.num x) (.num y) = evaluated (Spec.applyOp ar x y)
        by cases ar <;> rfl]
      exact delivery repair pending k h out cont

end Binary

end GWBasic.Proofs.Text.Expression
