import GWBasic.Proofs.Interactive.Conversion.Warnings

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Conversion

open AArch64
open Spec.MBF
open_packed

/- The three FOR conversions share the carry test and saturation code. -/
macro "loop_max " lo:ident " .. " hi:ident : tactic => `(tactic| (
  intro s neg c gas
  scan_pc $lo .. $hi
  refine ⟨_,rfl,?_,?_,?_⟩
  · keep_registers
  · simp [get_put]
  · have code := c.code
    have sign := c.sign
    cases neg <;> refine ⟨?_,?_,?_,?_⟩ <;> simp only [get_put,ite_true,reduceCtorEq,ite_false,code,sign] <;> rfl))

macro "loop_carry " x:term:max y:term:max : tactic => `(tactic| (
  intro gas s
  rw [more ($x _),more ($y _)]
  simp [compared_ge,BitVec.le_def,BitVec.lt_def]))

verify_text L.forLoop_48 .. L.forLoop_60
verify_text L.forLoop_144 .. L.forLoop_164

set_option maxHeartbeats 1500000 in
private theorem startWarning : Message textpc%L.forLoop_64 textpc%L.forLoop_144
    "Overflow\r\n".toUTF8.data.toList := by emit_scan_bytes

def startSite : Site textpc%L.forLoop_48 textpc%L.saveStart :=
  ⟨textpc%L.forLoop_52,textpc%L.forLoop_56,textpc%L.forLoop_64,textpc%L.forLoop_144,6,by decide,
    ⟨fun _ _ => more (textstep%L.forLoop_48 _),fun _ _ => more (textstep%L.forLoop_52 _)⟩,
    by loop_carry textstep%L.forLoop_56 textstep%L.forLoop_60,startWarning,
    by loop_max L.forLoop_144 .. L.forLoop_164⟩

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Conversion
