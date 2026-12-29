import GWBasic.Proofs.Interactive.Conversion.Warnings

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Conversion

verify_pc L.forLoop_48 .. L.forLoop_60
verify_pc L.forLoop_144 .. L.forLoop_164

set_option maxHeartbeats 1500000 in
private theorem startWarning : Message pc%L.forLoop_64 pc%L.forLoop_144
    "Overflow\r\n".toUTF8.data.toList := by emit_bytes

def startSite : Conversion.Site pc%L.forLoop_48 pc%L.saveStart :=
  ⟨pc%L.forLoop_52,pc%L.forLoop_56,pc%L.forLoop_64,pc%L.forLoop_144,6,by decide,
    ⟨fun _ _ => more (step%L.forLoop_48 _),fun _ _ => more (step%L.forLoop_52 _)⟩,
    by test_carry step%L.forLoop_56 step%L.forLoop_60,startWarning,
    by set_max L.forLoop_144 .. L.forLoop_164⟩

verify_pc L.saveStart_20 .. L.saveStart_32
verify_pc L.saveStart_116 .. L.saveStart_136

set_option maxHeartbeats 1500000 in
private theorem limitWarning : Message pc%L.saveStart_36 pc%L.saveStart_116
    "Overflow\r\n".toUTF8.data.toList := by emit_bytes

def limitSite : Conversion.Site pc%L.saveStart_20 pc%L.saveLimit :=
  ⟨pc%L.saveStart_24,pc%L.saveStart_28,pc%L.saveStart_36,pc%L.saveStart_116,6,by decide,
    ⟨fun _ _ => more (step%L.saveStart_20 _),fun _ _ => more (step%L.saveStart_24 _)⟩,
    by test_carry step%L.saveStart_28 step%L.saveStart_32,limitWarning,
    by set_max L.saveStart_116 .. L.saveStart_136⟩

verify_pc L.strideValue_4 .. L.strideValue_16
verify_pc L.strideValue_100 .. L.strideValue_120

set_option maxHeartbeats 1500000 in
private theorem stepWarning : Message pc%L.strideValue_20 pc%L.strideValue_100
    "Overflow\r\n".toUTF8.data.toList := by emit_bytes

def stepSite : Conversion.Site pc%L.strideValue_4 pc%L.saveStride :=
  ⟨pc%L.strideValue_8,pc%L.strideValue_12,pc%L.strideValue_20,pc%L.strideValue_100,6,by decide,
    ⟨fun _ _ => more (step%L.strideValue_4 _),fun _ _ => more (step%L.strideValue_8 _)⟩,
    by test_carry step%L.strideValue_12 step%L.strideValue_16,stepWarning,
    by set_max L.strideValue_100 .. L.strideValue_120⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
