import GWBasic.Proofs.Text.Expression.Binary.Logic.Numeric

/-! Every typed AND and OR matches the specification, including both possible conversion failures. -/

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


theorem selected (repair : Correction P) (isAnd : Bool) (left right : Datum) :
    Operation P (route left right) 31874 (operation isAnd) left right := by
  cases left with
  | num x =>
    cases right with
    | num y => exact numeric repair isAnd x y
    | str s => exact mixed repair isAnd x s
  | str str =>
    intro w shadow env r loc lines last dst st a n xs s m gas pending k h _ _ _ _ enough _
    rw [leftString]
    exact h.active.fail repair .typeMismatch pending (by unfold budget at enough;omega)

theorem operator (repair : Correction P) (isAnd : Bool) (left right : Datum) :
    Operation P textpc%L.logical 31878 (operation isAnd) left right := by
  intro w shadow env r loc lines last dst st a n xs s m gas pending k h lhs rhs tag limit enough cont
  obtain ⟨i,rfl⟩ := splitGas gas 4
  obtain ⟨t,fr,path⟩ := branch lhs.result rhs
  obtain ⟨g,u,le,last,kept,eq⟩ := h.machine.walk path i
  rw [eq]
  exact selected repair isAnd left right pending k (h.move fr last kept) (lhs.keep fr kept)
    (rhs.keep fr kept) ((fr.reg _ (by decide)).trans tag) limit (by omega) cont

theorem correct (repair : Correction P) : Logical P := by
  intro op tag left right
  rcases tag with rfl | rfl
  · exact operator repair true left right
  · exact operator repair false left right

end Logic

end Binary

end GWBasic.Proofs.Text.Expression
