import GWBasic.Proofs.Interactive.Entry
import GWBasic.Spec.TextStorage

/-! The shared line-number reader and its two call sites. -/

namespace GWBasic.Proofs.Interactive.Entry.Reader

verify_pc L.readLineNumber .. L.lineNumberEnd
verify_pc L.firstChar_8 .. L.lineNumberReady_24

abbrev Outcome := GWBasic.Core.Cycle GWBasic.AArch64.Model.State
abbrev quota := AArch64.slice
abbrev initialCost : Nat := 23
abbrev reservedWords : List String := []

end GWBasic.Proofs.Interactive.Entry.Reader

namespace GWBasic.Proofs.Interactive.Entry.Extended.Reader

verify_text L.readLineNumber .. L.lineNumberEnd
verify_text L.firstChar_8 .. L.lineNumberReady_24

abbrev Outcome := GWBasic.Proofs.Text.Block.Trace
abbrev quota := AArch64.Console.statementSlice
abbrev initialCost : Nat := 28
abbrev reservedWords := Spec.textKeywords

end GWBasic.Proofs.Interactive.Entry.Extended.Reader
