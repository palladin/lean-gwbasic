import GWBasic.Proofs.Interactive.Message

/-! The terminal diagnostic path for a rejected line number. No user
program is active, so the quotation omits the location and correction. -/

namespace GWBasic.Proofs.Interactive.Entry.Diagnostic

verify_pc L.startLine .. L.newline
verify_pc L.newline_20 .. L.newline_24
verify_pc L.syntax .. L.syntax_4
verify_pc L.syntax_104 .. L.syntax_108
verify_pc L.location .. L.location_4
verify_pc L.endMessage .. L.ok_4
verify_pc L.ok_40 .. L.ok_44
verify_pc L.device_prompt .. L.device_diagnostic

end GWBasic.Proofs.Interactive.Entry.Diagnostic
