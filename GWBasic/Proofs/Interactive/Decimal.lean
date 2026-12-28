import GWBasic.Proofs.Interactive.Decimal.Suffix
import GWBasic.Proofs.Interactive.Decimal.BuildFloat

namespace GWBasic.Proofs.Interactive.Entry.Scan.Decimal

/-- All decimal literals, including exponent syntax, precision selection,
line references, and the complete effect of an overflow warning. -/
theorem correct : Handler pc%L.decimal :=
  correct_of_builders ⟨integer_builder, float_builder⟩

end GWBasic.Proofs.Interactive.Entry.Scan.Decimal
