import GWBasic.Proofs.Text.Expression.Read
import GWBasic.Proofs.Text.Expression.Names
import GWBasic.Proofs.Text.Expression.Binary.Resume
import GWBasic.Proofs.Text.Expression.Binary.Typed
import GWBasic.Proofs.Text.Listing.Correction

/-! The complete expression evaluator, including nested calls, names, and device replies. -/

namespace GWBasic.Proofs.Text.Expression

/-- A call to the actual AArch64 expression evaluator implements the independent parser
and evaluator, with a matching effect tree for every continuation. -/
theorem correct {P : Invariant} : Read P :=
  read Control.Repair.correction (named Control.Repair.correction)
    (Binary.infixCase (Binary.applyOp Control.Repair.correction))

end GWBasic.Proofs.Text.Expression
