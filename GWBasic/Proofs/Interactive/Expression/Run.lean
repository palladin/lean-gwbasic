import GWBasic.Proofs.Interactive.Expression.Atom

/-! A non-line-number argument to RUN is fulld for its effects.
A successful expression then reports a type mismatch. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter trailingError)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}

private def mismatch (s : Spec.State) (p : Spec.Cursor) : Finish :=
  fun col _ _ => Spec.report .terminal {s with column := col} p.line .typeMismatch

private theorem runSpec (s : Spec.State) (p : Spec.Cursor) (xs : Code) :
    respond s p (splitArgs xs).2 (Run.expression (splitArgs xs).1) =
      present s p (full s.work.vars (splitArgs xs).1) (mismatch s p) := by
  rw [Run.expression, full]
  cases expression (splitArgs xs).1 with
  | error => rfl
  | ok pair =>
    obtain ⟨e, tail⟩ := pair
    change Spec.executeStatement _ _ _ (.runExpression e) = _
    rw [Spec.executeStatement, read, present, deliver_bind]
    congr 1
    funext col out
    cases out <;> rfl

theorem runCorrect : Run.Expression := by
  intro s p stop gas m xs h cur shape free lo
  have room := enough p
  have limit := bound cur shape
  unfold capacity at room
  obtain ⟨j, rfl⟩ := splitGas gas 1
  rw [runSpec, more (step%L.runType _)]
  apply atom h cur shape free pc%L.runType_4 (budget := reserve p + 240) (by omega) (by omega)
  intro col g ys v t _ status _ _ _ _ _ fuel
  obtain ⟨u, rfl⟩ := splitGas g 1
  rw [more (step%L.runType_4 _)]
  exact diagnostic .typeMismatch status (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
