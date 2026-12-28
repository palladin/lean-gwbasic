import GWBasic.Proofs.Interactive.Expression.Semantics

/-! Evaluation of a left-associated chain, including prior warnings on a malformed right operand. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces AddOp)
open Spec.Parser (operand factor expression primary rejectAfter trailingError addend?)

def extend (vars : Values) (limit : Nat) (left : Value) (rest : Code) : Result :=
  match addend? rest with
  | none => .ok (left, rest)
  | some (op, tail) =>
    if _h : tail.length < limit then
      (evaluate vars tail).bind fun (v, next) =>
        (Value.combine op left v).bind fun ans => extend vars tail.length ans next
    else .error .syntaxError
termination_by limit

private theorem read_reject (vars : Values) (left : Expr) (d : Diagnostic) :
    read vars (do return (← rejectAfter left d, [])) =
      (left.eval vars).bind fun _ => .error d := by
  cases left <;> simp [read, bind, Except.bind, pure, Except.pure, rejectAfter,
    Expr.eval, Evaluation.bind, bind_assoc]

private theorem read_more (vars : Values) (limit : Nat) (left : Expr) (rest : Code) :
    read vars (Spec.Parser.more limit left rest) =
      (left.eval vars).bind fun v => extend vars limit v rest := by
  induction limit using Nat.strongRecOn generalizing left rest with
  | ind limit ih =>
    rw [Spec.Parser.more]
    cases h : addend? rest with
    | none => simp only [extend, h]; rfl
    | some pair =>
      obtain ⟨op, tail⟩ := pair
      conv => rhs; arg 2; ext v; rw [extend, h]
      by_cases lt : tail.length < limit
      · simp only [dite_eq_left lt, evaluate]
        cases f : factor tail with
        | error d => exact read_reject vars left d
        | ok pair =>
          obtain ⟨right, next⟩ := pair
          rw [ih _ lt, Expr.eval, read]
          simp only [bind_assoc, Evaluation.bind]
      · simp only [dite_eq_right lt]
        exact read_reject vars left .syntaxError

theorem full_bind (vars : Values) (xs : Code) :
    full vars xs = (evaluate vars xs).bind fun (v, rest) =>
      extend vars (spaces xs).length v rest := by
  rw [full, expression, evaluate]
  cases factor xs with
  | error => rfl
  | ok pair =>
    obtain ⟨e, rest⟩ := pair
    rw [read, bind_assoc]
    exact read_more vars _ e rest

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
