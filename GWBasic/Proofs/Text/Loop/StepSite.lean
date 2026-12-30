import GWBasic.Proofs.Interactive.Conversion.Warnings
import GWBasic.Proofs.Text.Loop.StartSite

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Conversion

open AArch64
open Spec.MBF
open_packed

verify_text L.strideValue_4 .. L.strideValue_16
verify_text L.strideValue_100 .. L.strideValue_120

set_option maxHeartbeats 1500000 in
private theorem stepWarning : Message textpc%L.strideValue_20 textpc%L.strideValue_100
    "Overflow\r\n".toUTF8.data.toList := by emit_scan_bytes

def stepSite : Site textpc%L.strideValue_4 textpc%L.checkStride :=
  ⟨textpc%L.strideValue_8,textpc%L.strideValue_12,textpc%L.strideValue_20,textpc%L.strideValue_100,6,by decide,
    ⟨fun _ _ => more (textstep%L.strideValue_4 _),fun _ _ => more (textstep%L.strideValue_8 _)⟩,
    by loop_carry textstep%L.strideValue_12 textstep%L.strideValue_16,stepWarning,
    by loop_max L.strideValue_100 .. L.strideValue_120⟩

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Conversion
