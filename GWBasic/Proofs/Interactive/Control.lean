import GWBasic.Proofs.Interactive.Assignment.Command
import GWBasic.Proofs.Interactive.Expression.Clear
import GWBasic.Proofs.Interactive.Expression.Run
import GWBasic.Proofs.Interactive.Print.Command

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
    | print => exact Printing.correct
    | goTo => exact gotoCommand fixLine
    | run => exact runCommand Expression.runCorrect fixLine
    | list => exact listCommand fixLine
    | new => exact newCommand fixLine
    | edit => exact editCommand Listing.renderLine fixLine
    | cls => exact Expression.Clear.correct
    | finish => exact finishCommand fixLine
    | rem => exact rem
    | stop => exact stopCommand fixLine
    | data => exact dataCommand
    | letVar => exact Assignment.explicitLet
    | cint => exact invalidFunction fixLine (.inl rfl)
    | csng => exact invalidFunction fixLine (.inr (.inl rfl))
    | cdbl => exact invalidFunction fixLine (.inr (.inr rfl))
    | system => exact systemCommand fixLine
  | char c =>
    by_cases name : 65 ≤ c.toNat ∧ c.toNat < 91
    · exact Assignment.implicitLet c name
    · exact invalidChar fixLine c name
  | hex | octal | numeric =>
    intro h start _ _ enough
    rw [Spec.execute, Spec.parseStatement, start]
    exact fixLine h (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
