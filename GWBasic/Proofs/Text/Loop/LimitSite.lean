import GWBasic.Proofs.Interactive.Conversion.Warnings
import GWBasic.Proofs.Text.Loop.StartSite

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Conversion

open AArch64
open Spec.MBF
open_packed

verify_text L.saveStart_36 .. L.saveStart_48
verify_text L.saveStart_132 .. L.saveStart_152

set_option maxHeartbeats 1500000 in
private theorem limitWarning : Message textpc%L.saveStart_52 textpc%L.saveStart_132
    "Overflow\r\n".toUTF8.data.toList := by emit_scan_bytes

def limitSite : Site textpc%L.saveStart_36 textpc%L.saveLimit :=
  ⟨textpc%L.saveStart_40,textpc%L.saveStart_44,textpc%L.saveStart_52,textpc%L.saveStart_132,6,by decide,
    ⟨fun _ _ => more (textstep%L.saveStart_36 _),fun _ _ => more (textstep%L.saveStart_40 _)⟩,
    by loop_carry textstep%L.saveStart_44 textstep%L.saveStart_48,limitWarning,
    by loop_max L.saveStart_132 .. L.saveStart_152⟩

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Conversion
