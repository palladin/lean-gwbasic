import GWBasic.Proofs.Interactive.Chunk
import GWBasic.Proofs.Interactive.VerifyDecision

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Radix

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc L.basedPrefix .. L.saveRadix_8
verify_pc L.skipZeros .. L.skipZeros_44
verify_pc L.checkNextDigit .. L.radixNext_4
verify_pc L.radixDigit .. L.radixCopy_16

verify_decision prefixCase L.basedPrefix_12 .. L.basedPrefix_28
verify_decision lookCase L.skipZeros_28 .. L.skipZeros_44
verify_decision lookDigit L.checkNextDigit .. L.checkHexDigit_20
verify_decision digitCase L.radixDigit .. L.radixLetter_12

theorem copy : Copies pc%L.radixCopy pc%L.radixCopy_16 := by
  intro gas s
  rw [more (step%L.radixCopy _), more (step%L.radixCopy_4 _), more (step%L.radixCopy_8 _), more (step%L.radixCopy_12 _)]
  simp [get_put, get_write, copying]

end Radix
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
