import GWBasic.Proofs.Interactive.Control.Location

/-! Each error label calls startLine and device_diagnostic, then
writes the exact GW-BASIC text before the shared location routine. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open Diagnostic
open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

def errorPC : Spec.Diagnostic → Int64
  | .syntaxError => pc%L.syntax
  | .missing => pc%L.missing
  | .undefinedLine => pc%L.undefinedLine
  | .illegal => pc%L.illegal
  | .typeMismatch => pc%L.typeMismatch
  | .memory => pc%L.memoryError
  | .overflow => pc%L.overflow
  | .stopped => pc%L.break
  | .file => pc%L.fileError
  | .returnWithoutGoSub => pc%L.noSub
  | .forWithoutNext => pc%L.noNext
  | .nextWithoutFor => pc%L.noFor

structure ErrorText (d : Spec.Diagnostic) (dst : Int64) : Prop where
  start : ∀ gas s, exec (gas+1) (errorPC d) s =
    exec gas pc%L.startLine (s.put .X30 (errorPC d + 4).toUInt64.toBitVec)
  notice : ∀ gas s, exec (gas+1) (errorPC d + 4) s =
    exec gas pc%L.device_diagnostic (s.put .X30 (errorPC d + 8).toUInt64.toBitVec)
  text : Message (errorPC d + 8) dst d.text.toUTF8.data.toList

def ErrorLabel (d : Spec.Diagnostic) : Prop :=
  ∃ dst, ErrorText d dst ∧ ∀ gas s, exec (gas+1) dst s = exec gas pc%L.location s

namespace Messages

theorem syntaxError : ErrorText .syntaxError pc%L.syntax_104 :=
  ⟨fun _ s => more (step%L.syntax s), fun _ s => more (step%L.syntax_4 s), syntax_message⟩

verify_pc L.missing .. L.missing_4
verify_pc L.missing_128

private theorem missing_message : Message pc%L.missing_8 pc%L.missing_128 "Missing operand".toUTF8.data.toList :=
  (Message.append (b := pc%L.missing_56) (xs := "Missin".toUTF8.data.toList) (ys := "g operand".toUTF8.data.toList)
    (by emit_bytes) (Message.append (b := pc%L.missing_104) (xs := "g oper".toUTF8.data.toList) (ys := "and".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)))

theorem missing : ErrorLabel .missing :=
  ⟨pc%L.missing_128, ⟨fun _ s => more (step%L.missing s), fun _ s => more (step%L.missing_4 s),
    missing_message⟩, fun _ s => more (step%L.missing_128 s)⟩

theorem undefinedLine : ErrorLabel .undefinedLine :=
  ⟨pc%L.undefinedLine_176, ⟨fun _ s => more (step%L.undefinedLine s), fun _ s => more (step%L.undefinedLine_4 s),
    Diagnostic.undefinedLine_message⟩, fun _ s => more (step%L.undefinedLine_176 s)⟩

verify_pc L.illegal .. L.illegal_4
verify_pc L.illegal_176

private theorem illegal_message : Message pc%L.illegal_8 pc%L.illegal_176 "Illegal function call".toUTF8.data.toList :=
  (Message.append (b := pc%L.illegal_56) (xs := "Illega".toUTF8.data.toList) (ys := "l function call".toUTF8.data.toList)
    (by emit_bytes) (Message.append (b := pc%L.illegal_104) (xs := "l func".toUTF8.data.toList) (ys := "tion call".toUTF8.data.toList)
    (by emit_bytes) (Message.append (b := pc%L.illegal_152) (xs := "tion c".toUTF8.data.toList) (ys := "all".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes))))

theorem illegal : ErrorLabel .illegal :=
  ⟨pc%L.illegal_176, ⟨fun _ s => more (step%L.illegal s), fun _ s => more (step%L.illegal_4 s),
    illegal_message⟩, fun _ s => more (step%L.illegal_176 s)⟩

verify_pc L.typeMismatch .. L.typeMismatch_4
verify_pc L.typeMismatch_112

private theorem typeMismatch_message : Message pc%L.typeMismatch_8 pc%L.typeMismatch_112 "Type mismatch".toUTF8.data.toList :=
  (Message.append (b := pc%L.typeMismatch_56) (xs := "Type m".toUTF8.data.toList) (ys := "ismatch".toUTF8.data.toList)
    (by emit_bytes) (Message.append (b := pc%L.typeMismatch_104) (xs := "ismatc".toUTF8.data.toList) (ys := "h".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)))

theorem typeMismatch : ErrorLabel .typeMismatch :=
  ⟨pc%L.typeMismatch_112, ⟨fun _ s => more (step%L.typeMismatch s), fun _ s => more (step%L.typeMismatch_4 s),
    typeMismatch_message⟩, fun _ s => more (step%L.typeMismatch_112 s)⟩

theorem memory : ErrorLabel .memory :=
  ⟨pc%L.memoryError_112, ⟨fun _ s => more (step%L.memoryError s), fun _ s => more (step%L.memoryError_4 s),
    Diagnostic.memory_message⟩, fun _ s => more (step%L.memoryError_112 s)⟩

verify_pc L.overflow .. L.overflow_4
verify_pc L.overflow_72

private theorem overflow_message : Message pc%L.overflow_8 pc%L.overflow_72 "Overflow".toUTF8.data.toList :=
  (Message.append (b := pc%L.overflow_56) (xs := "Overfl".toUTF8.data.toList) (ys := "ow".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes))

theorem overflow : ErrorLabel .overflow :=
  ⟨pc%L.overflow_72, ⟨fun _ s => more (step%L.overflow s), fun _ s => more (step%L.overflow_4 s),
    overflow_message⟩, fun _ s => more (step%L.overflow_72 s)⟩

verify_pc L.break .. L.break_4
verify_pc L.break_48

private theorem stopped_message : Message pc%L.break_8 pc%L.break_48 "Break".toUTF8.data.toList :=
  (by emit_bytes)

theorem stopped : ErrorLabel .stopped :=
  ⟨pc%L.break_48, ⟨fun _ s => more (step%L.break s), fun _ s => more (step%L.break_4 s),
    stopped_message⟩, fun _ s => more (step%L.break_48 s)⟩

verify_pc L.fileError .. L.fileError_4
verify_pc L.fileError_120

private theorem file_message : Message pc%L.fileError_8 pc%L.fileError_120 "File not found".toUTF8.data.toList :=
  (Message.append (b := pc%L.fileError_56) (xs := "File n".toUTF8.data.toList) (ys := "ot found".toUTF8.data.toList)
    (by emit_bytes) (Message.append (b := pc%L.fileError_104) (xs := "ot fou".toUTF8.data.toList) (ys := "nd".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)))

theorem file : ErrorLabel .file :=
  ⟨pc%L.fileError_120, ⟨fun _ s => more (step%L.fileError s), fun _ s => more (step%L.fileError_4 s),
    file_message⟩, fun _ s => more (step%L.fileError_120 s)⟩

verify_pc L.noSub .. L.noSub_4
verify_pc L.noSub_168

theorem returnWithoutGoSub : ErrorLabel .returnWithoutGoSub := by
  refine ⟨pc%L.noSub_168, ⟨fun _ s => more (step%L.noSub s),
    fun _ s => more (step%L.noSub_4 s), ?_⟩, fun _ s => more (step%L.noSub_168 s)⟩
  exact Message.append (a := pc%L.noSub_8) (b := pc%L.noSub_72)
    (xs := "RETURN w".toUTF8.data.toList) (ys := "ithout GOSUB".toUTF8.data.toList)
    (by emit_bytes) (Message.append (b := pc%L.noSub_120)
      (xs := "ithout".toUTF8.data.toList) (ys := " GOSUB".toUTF8.data.toList)
      (by emit_bytes) (by emit_bytes))

verify_pc L.noNext .. L.noNext_4
verify_pc L.noNext_136

theorem forWithoutNext : ErrorLabel .forWithoutNext := by
  refine ⟨pc%L.noNext_136, ⟨fun _ s => more (step%L.noNext s),
    fun _ s => more (step%L.noNext_4 s), ?_⟩, fun _ s => more (step%L.noNext_136 s)⟩
  exact Message.append (a := pc%L.noNext_8) (b := pc%L.noNext_72)
    (xs := "FOR with".toUTF8.data.toList) (ys := "out NEXT".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)

verify_pc L.noFor .. L.noFor_4
verify_pc L.noFor_136

theorem nextWithoutFor : ErrorLabel .nextWithoutFor := by
  refine ⟨pc%L.noFor_136, ⟨fun _ s => more (step%L.noFor s),
    fun _ s => more (step%L.noFor_4 s), ?_⟩, fun _ s => more (step%L.noFor_136 s)⟩
  exact Message.append (a := pc%L.noFor_8) (b := pc%L.noFor_72)
    (xs := "NEXT wit".toUTF8.data.toList) (ys := "hout FOR".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)

end Messages

theorem label {d} (ne : d ≠ Spec.Diagnostic.syntaxError) : ErrorLabel d := by
  cases d with
  | syntaxError => contradiction
  | missing => exact Messages.missing
  | undefinedLine => exact Messages.undefinedLine
  | illegal => exact Messages.illegal
  | typeMismatch => exact Messages.typeMismatch
  | memory => exact Messages.memory
  | overflow => exact Messages.overflow
  | stopped => exact Messages.stopped
  | file => exact Messages.file
  | returnWithoutGoSub => exact Messages.returnWithoutGoSub
  | forWithoutNext => exact Messages.forWithoutNext
  | nextWithoutFor => exact Messages.nextWithoutFor

end GWBasic.Proofs.Interactive.Entry.Flow
