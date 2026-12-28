import GWBasic.Proofs.Interactive.Verify
import GWBasic.Proofs.Interactive.Writes

/-! Shared numeric storage and conversion routines. -/

namespace GWBasic.Proofs.Interactive.Entry.Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc L.writePacked .. L.writeMantissa_36
verify_pc L.writeMantissa_40 .. L.writePair_24
verify_pc L.normalise .. L.pairReady_4
verify_pc L.lowLimb .. L.shiftMagnitude_16
verify_pc L.fitPrecision .. L.normalDone
verify_pc L.divideTen .. L.divDone
verify_pc L.multiplyTen .. L.multiplyTen_52
verify_pc L.mulSingle .. L.mulDone

end GWBasic.Proofs.Interactive.Entry.Packed
