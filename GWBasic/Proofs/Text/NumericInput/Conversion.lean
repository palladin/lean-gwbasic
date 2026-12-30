import GWBasic.Proofs.Interactive.Conversion.Warnings
import GWBasic.Proofs.Text.Scalar.Width
import GWBasic.Proofs.Text.NumericInput.Row

/-! Specialize the common conversion proof to the two calls in the INPUT
write pass. Integer overflow stops the statement. A floating-point carry
prints the warning and stores the largest finite single. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Conversion

open AArch64
open Spec.MBF
open_packed

verify_text L.inputValue_12 .. L.inputValue_28
verify_text L.inputValue_112 .. L.inputValue_132

set_option maxHeartbeats 1500000 in
private theorem inputMessage : Message textpc%L.inputValue_32 textpc%L.inputValue_112
    "Overflow\r\n".toUTF8.data.toList := by emit_scan_bytes

private theorem inputMax : SetMax textpc%L.inputValue_112 textpc%L.writeField 6 := by
  intro s neg c gas
  scan_pc L.inputValue_112 .. L.inputValue_132
  refine ⟨_,rfl,?_,?_,?_⟩
  · keep_registers
  · simp [get_put]
  · have code := c.code
    have sign := c.sign
    cases neg <;> refine ⟨?_,?_,?_,?_⟩ <;> simp only [get_put,ite_true,reduceCtorEq,ite_false,code,sign] <;> rfl

private theorem inputCheck : CheckCarry textpc%L.inputValue_24 textpc%L.inputValue_32 textpc%L.writeField := by
  intro gas s
  rw [more (textstep%L.inputValue_24 _),more (textstep%L.inputValue_28 _)]
  simp [compared_ge,BitVec.le_def,BitVec.lt_def]

def inputSite : Site textpc%L.inputValue_16 textpc%L.writeField :=
  ⟨textpc%L.inputValue_20,textpc%L.inputValue_24,textpc%L.inputValue_32,textpc%L.inputValue_112,
    6,by decide,⟨fun _ _ => more (textstep%L.inputValue_16 _),fun _ _ => more (textstep%L.inputValue_20 _)⟩,
    inputCheck,inputMessage,inputMax⟩

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Conversion
