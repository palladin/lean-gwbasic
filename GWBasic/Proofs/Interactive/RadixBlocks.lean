import GWBasic.Proofs.Interactive.Chunk
import GWBasic.Proofs.Interactive.VerifyDecision

namespace GWBasic.Proofs.Interactive.Entry.Scan.Radix

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc 2728 .. 2800
verify_pc 2804 .. 2848
verify_pc 2852 .. 2928
verify_pc 2932 .. 3008

verify_decision prefixCase 2740 .. 2756
verify_decision lookCase 2832 .. 2848
verify_decision lookDigit 2852 .. 2904
verify_decision digitCase 2932 .. 2988

theorem copy : Copies 2992 3008 := by
  intro gas s
  rw [more (at2992 _), more (at2996 _), more (at3000 _), more (at3004 _)]
  simp [get_put, get_write, copying]

end GWBasic.Proofs.Interactive.Entry.Scan.Radix
