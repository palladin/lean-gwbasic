import GWBasic.Proofs.Interactive.Expression.Stack

/-! A completed operand falls through to the operator dispatcher. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {b : UInt8}

abbrev Finish := Nat → Value → Code → Spec.Response

def present (s : Spec.State) (p : Spec.Cursor) (r : Result) (finish : Finish) : Spec.Response :=
  r.deliver s.column fun col out => match out with
    | .error d => Spec.report .terminal {s with column := col} p.line d
    | .ok (v, rest) => finish col v rest

theorem readExpression (vars : Values) (xs : Code) :
    Spec.expression vars xs = full vars xs := by
  rw [Spec.expression, full]
  cases Spec.Parser.expression xs <;> rfl

/-- FOR and IF both continue after the expression, with the column left
by any warnings and a cursor into the remaining source. -/
theorem evaluate_eq_present (s : Spec.State) (p : Spec.Cursor) (r : Result)
    (next : Spec.State → Value × Code → Spec.Response) :
    Spec.evaluate .terminal s p.line r next =
      present s p r (fun col v rest => next {s with column := col} (v, rest)) := by
  unfold Spec.evaluate present
  congr 1
  funext col out
  cases out with
  | error => rfl
  | ok pair => cases pair; rfl

theorem present_bind (s : Spec.State) (p : Spec.Cursor) (r : Result)
    (f : Value × Code → Result) (finish : Finish) :
    present s p (r.bind f) finish =
      present s p r (fun col v rest => present {s with column := col} p (f (v, rest)) finish) := by
  unfold present
  rw [deliver_bind]
  congr 1
  funext col out
  cases out <;> rfl

abbrev Success (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (st : Stack)
    (xs : Code) (budget : Nat) (finish : Finish) :=
  ∀ {col g ys v t}, Consumed xs ys → Context {s with column := col} p stop st ys t →
    Holds t v → budget + cost ys + 300 ≤ g →
    Sim (finish col v (splitArgs ys).1) (exec g pc%L.atomReady t)

abbrev Step (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (st : Stack)
    (xs : Code) (budget : Nat) (r : Result) (run : Cycle Model.State) : Prop :=
  ∀ finish, Success s p stop st xs budget finish → Sim (present s p r finish) run

theorem resolved {budget : Nat} (h : Context s p stop st ys m) (val : Holds m v)
    (used : Consumed xs ys) (_base : reserve p ≤ budget) (lo : budget + cost ys + 308 ≤ gas) :
    Step s p stop st xs budget (check (splitArgs ys).1 v) (exec gas pc%L.atomEnd m) := by
  intro finish k
  exact k used h val (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
