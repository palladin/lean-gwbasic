import GWBasic.Proofs.Text.Tests

/-! The two-limb decimal scanner, including exponent syntax and
the entry points of the MBF routines. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Decimal

verify_pc L.decimal .. L.decimalStart_28
verify_pc L.literalDigit .. L.countDigit
verify_pc L.accumulateDigit .. L.saveHighLimb_8
verify_pc L.literalSpaces .. L.literalPoint_12
verify_pc L.literalSuffix .. L.literalDefault_48
verify_pc L.lineReference .. L.exponentD
verify_pc L.exponentStart .. L.exponentChar_28
verify_pc L.exponentChar_32 .. L.autoPrecision_12
verify_pc L.buildFloat .. L.zeroSingle
verify_pc L.applyPower .. L.literalRounding_8
verify_pc L.literalOverflow .. L.literalOverflow_76
verify_pc L.literalOverflow_80 .. L.emitLiteral_20

end Decimal
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
