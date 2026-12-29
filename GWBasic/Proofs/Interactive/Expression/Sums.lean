import GWBasic.Proofs.Interactive.Expression.Semantics

/-! Evaluation of a left-associated chain, including prior warnings on a malformed right operand. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core
open Spec (Code Expr Value Values Evaluation Diagnostic spaces)
open Spec.Parser (expression rejectAfter operator? level)

def item (n : Nat) (vars : Values) (xs : Code) := read vars (level n xs)

def extend (n : Nat) (vars : Values) (limit : Nat) (left : Value) (rest : Code) : Result :=
  match operator? (n+1) rest with
  | none => .ok (left, rest)
  | some (op, tail) =>
    if _h : tail.length < limit then
      (item n vars tail).bind fun (v, next) =>
        (Spec.applyOp op left v).bind fun ans => extend n vars tail.length ans next
    else .error .syntaxError
termination_by limit

private theorem read_reject (vars : Values) (left : Expr) (d : Diagnostic) :
    read vars (do return (← rejectAfter left d, [])) =
      (left.eval vars).bind fun _ => .error d := by
  cases left <;> simp [read, bind, Except.bind, pure, Except.pure, rejectAfter,
    Expr.eval, Evaluation.bind, bind_assoc]

private theorem read_more (n : Nat) (vars : Values) (limit : Nat) (left : Expr) (rest : Code) :
    read vars (Spec.Parser.more n limit left rest) =
      (left.eval vars).bind fun v => extend n vars limit v rest := by
  induction limit using Nat.strongRecOn generalizing left rest with
  | ind limit ih =>
    rw [Spec.Parser.more]
    cases h : operator? (n+1) rest with
    | none => simp only [extend, h]; rfl
    | some pair =>
      obtain ⟨op, tail⟩ := pair
      conv => rhs; arg 2; ext v; rw [extend, h]
      by_cases lt : tail.length < limit
      · simp only [dite_eq_left lt, item]
        cases f : level n tail with
        | error d => exact read_reject vars left d
        | ok pair =>
          obtain ⟨right, next⟩ := pair
          rw [ih _ lt, Expr.eval, read]
          simp only [bind_assoc, Evaluation.bind]
      · simp only [dite_eq_right lt]
        exact read_reject vars left .syntaxError

theorem level_bind (n : Nat) (vars : Values) (xs : Code) :
    item (n+1) vars xs = (item n vars xs).bind fun (v, rest) =>
      extend n vars (spaces xs).length v rest := by
  unfold item
  rw [level]
  cases level n xs with
  | error => rfl
  | ok pair =>
    obtain ⟨e, rest⟩ := pair
    rw [read, bind_assoc]
    exact read_more n vars _ e rest

theorem full_bind (vars : Values) (xs : Code) :
    full vars xs = (item 4 vars xs).bind fun (v, rest) =>
      extend 4 vars (spaces xs).length v rest := by
  rw [full, expression]
  exact level_bind 4 vars xs

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
