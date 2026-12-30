import GWBasic.Proofs.Text.Shared

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

/- The LIST table contains a compare, a conditional branch, a sequence
of byte writes and a final branch for each keyword. -/
verify_text L.listToken .. L.list_after_MOD
verify_text L.list_after_MOD_4 .. L.list_after_OR_20

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
