import GWBasic.Proofs.Interactive.Conversion.Warnings

/-! The two real-power coercions have distinct branch targets. Each reports its own warning and saturates its own operand. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Conversion
open Core AArch64 Interactive
open Interactive.Entry (Frame compared get_put compared_ge)
open Interactive.Entry.Packed (Holds signWord)
open Interactive.Entry.Scan.Extended (Message more exec)
open Interactive.Entry.Scan.Extended.Conversion (Site)


private theorem largest {s : CPU.State} {neg : Bool} (code : s.get .X15 = 4) (sign : s.get .X23 = signWord neg)
    (expo : s.get .X14 = 255) (mag : s.get .X17 = 4294967040) :
    Holds s (Spec.MBF.largest .single neg) := by
  cases neg <;> exact ⟨sign,code,expo,by rw [mag];rfl⟩

verify_text L.realPower .. L.realPower_12
verify_text L.realPower_96 .. L.realPower_116

private theorem baseMessage : Message textpc%L.realPower_16 textpc%L.realPower_96 "Overflow\r\n".toUTF8.data.toList := by
  emit_scan_bytes

def baseSite : Site textpc%L.realPower textpc%L.powerSave := by
  refine ⟨textpc%L.realPower_4,textpc%L.realPower_8,textpc%L.realPower_16,textpc%L.realPower_96,6,by decide,
    ⟨fun _ _ => more (textstep%L.realPower _),fun _ _ => more (textstep%L.realPower_4 _)⟩,?_,baseMessage,?_⟩
  · intro gas s
    rw [more (textstep%L.realPower_8 _),more (textstep%L.realPower_12 _)]
    simp [compared_ge,BitVec.le_def,BitVec.lt_def]
  · intro s neg c gas
    scan_pc L.realPower_96 .. L.realPower_116
    refine ⟨_,rfl,?_,?_,largest ?_ ?_ ?_ ?_⟩
    · keep_registers
    all_goals simp [get_put,c.code,c.sign]

verify_text L.powerSave_32 .. L.powerSave_44
verify_text L.powerSave_128 .. L.powerSave_148

private theorem exponentMessage : Message textpc%L.powerSave_48 textpc%L.powerSave_128 "Overflow\r\n".toUTF8.data.toList := by
  emit_scan_bytes

def exponentSite : Site textpc%L.powerSave_32 textpc%L.powerSplit := by
  refine ⟨textpc%L.powerSave_36,textpc%L.powerSave_40,textpc%L.powerSave_48,textpc%L.powerSave_128,6,by decide,
    ⟨fun _ _ => more (textstep%L.powerSave_32 _),fun _ _ => more (textstep%L.powerSave_36 _)⟩,?_,exponentMessage,?_⟩
  · intro gas s
    rw [more (textstep%L.powerSave_40 _),more (textstep%L.powerSave_44 _)]
    simp [compared_ge,BitVec.le_def,BitVec.lt_def]
  · intro s neg c gas
    scan_pc L.powerSave_128 .. L.powerSave_148
    refine ⟨_,rfl,?_,?_,largest ?_ ?_ ?_ ?_⟩
    · keep_registers
    all_goals simp [get_put,c.code,c.sign]

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Conversion
