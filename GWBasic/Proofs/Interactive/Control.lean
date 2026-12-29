import GWBasic.Proofs.Interactive.Loop.Header
import GWBasic.Proofs.Interactive.Control.If
import GWBasic.Proofs.Interactive.Control.GoSub
import GWBasic.Proofs.Interactive.Control.ReturnSub
import GWBasic.Proofs.Interactive.Expression.Reduce
import GWBasic.Proofs.Interactive.Assignment.Command
import GWBasic.Proofs.Interactive.Expression.Clear
import GWBasic.Proofs.Interactive.Expression.Run
import GWBasic.Proofs.Interactive.Print.Command
import GWBasic.Proofs.Interactive.Input.Command

/-! The statement dispatch is exhaustive over source tokens and keywords.
Each branch starts at the instruction selected by the quotation. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open Spec (Token)

theorem handler (x : Token) : Handle x := by
  have fixLine : Correction := correction Listing.renderLine
  intro s p stop gas m xs
  cases x with
  | keyword k =>
    cases k with
    | print => exact Printing.correct Expression.operators
    | goTo => exact gotoCommand fixLine
    | run => exact runCommand (Expression.runCorrect Expression.operators) fixLine
    | list => exact listCommand fixLine
    | new => exact newCommand fixLine
    | edit => exact editCommand Listing.renderLine fixLine
    | cls => exact Expression.Clear.correct Expression.operators
    | finish => exact finishCommand fixLine
    | rem => exact rem
    | stop => exact stopCommand fixLine
    | data => exact dataCommand
    | letVar => exact Assignment.explicitLet Expression.operators
    | cint => exact invalidFunction fixLine (.inl rfl)
    | csng => exact invalidFunction fixLine (.inr (.inl rfl))
    | cdbl => exact invalidFunction fixLine (.inr (.inr rfl))
    | system => exact systemCommand fixLine
    | branch => exact Conditional.correct fixLine
    | forLoop => exact Loop.forCorrect Expression.operators
    | nextLoop => exact Loop.nextCorrect
    | goSub => exact Subroutine.correct fixLine
    | returnSub => exact Subroutine.returnCorrect fixLine
    | input => exact Input.correct fixLine
    | otherwise =>
      intro h start _ cur enough
      rw [Spec.execute, parse_command start (by decide)]
      exact endLine h.active h.place cur.toBuffer cur.ptr (by omega)
    | «to» | thenDo | stride | modulo =>
      intro h start _ _ enough
      rw [Spec.execute, parse_command start (by decide)]
      exact fixLine h (by omega)
  | char c =>
    by_cases name : 65 ≤ c.toNat ∧ c.toNat < 91
    · exact Assignment.implicitLet Expression.operators c name
    · exact invalidChar fixLine c name
  | hex | octal | numeric =>
    intro h start _ _ enough
    rw [Spec.execute, Spec.parseStatement, start]
    exact fixLine h (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
