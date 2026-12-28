import GWBasic.Proofs.Interactive.Control.Location

/-! Each error label calls startLine and device_diagnostic, then
writes the exact GW-BASIC text before the shared location routine. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

def errorPC : Spec.Diagnostic → Int64
  | .syntaxError => 10872
  | .missing => 10992
  | .undefinedLine => 11124
  | .illegal => 11304
  | .typeMismatch => 11484
  | .memory => 11600
  | .overflow => 11716
  | .stopped => 11792
  | .file => 11844

structure ErrorText (d : Spec.Diagnostic) (dst : Int64) : Prop where
  start : ∀ gas s, exec (gas+1) (errorPC d) s =
    exec gas 7196 (s.put .X30 (errorPC d + 4).toUInt64.toBitVec)
  notice : ∀ gas s, exec (gas+1) (errorPC d + 4) s =
    exec gas 12112 (s.put .X30 (errorPC d + 8).toUInt64.toBitVec)
  text : Message (errorPC d + 8) dst d.text.toUTF8.data.toList

def ErrorLabel (d : Spec.Diagnostic) : Prop :=
  ∃ dst, ErrorText d dst ∧ ∀ gas s, exec (gas+1) dst s = exec gas 11968 s

private theorem join {a b c xs ys} (left : Message a b xs) (right : Message b c ys) :
    Message a c (xs ++ ys) := by
  induction left with
  | done => exact right
  | byte load bl _ ih => exact .byte load bl (ih right)

namespace Messages

theorem syntaxError : ErrorText .syntaxError 10976 :=
  ⟨fun _ s => more (Diagnostic.at10872 s), fun _ s => more (Diagnostic.at10876 s), syntax_message⟩

verify_pc 10992 .. 10996
verify_pc 11120

private theorem missing_message : Message 11000 11120 "Missing operand".toUTF8.data.toList :=
  (join (b := 11048) (xs := "Missin".toUTF8.data.toList) (ys := "g operand".toUTF8.data.toList)
    (by emit_bytes) (join (b := 11096) (xs := "g oper".toUTF8.data.toList) (ys := "and".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)))

theorem missing : ErrorLabel .missing :=
  ⟨11120, ⟨fun _ s => more (at10992 s), fun _ s => more (at10996 s),
    missing_message⟩, fun _ s => more (at11120 s)⟩

theorem undefinedLine : ErrorLabel .undefinedLine :=
  ⟨11300, ⟨fun _ s => more (Diagnostic.at11124 s), fun _ s => more (Diagnostic.at11128 s),
    Diagnostic.undefinedLine_message⟩, fun _ s => more (Diagnostic.at11300 s)⟩

verify_pc 11304 .. 11308
verify_pc 11480

private theorem illegal_message : Message 11312 11480 "Illegal function call".toUTF8.data.toList :=
  (join (b := 11360) (xs := "Illega".toUTF8.data.toList) (ys := "l function call".toUTF8.data.toList)
    (by emit_bytes) (join (b := 11408) (xs := "l func".toUTF8.data.toList) (ys := "tion call".toUTF8.data.toList)
    (by emit_bytes) (join (b := 11456) (xs := "tion c".toUTF8.data.toList) (ys := "all".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes))))

theorem illegal : ErrorLabel .illegal :=
  ⟨11480, ⟨fun _ s => more (at11304 s), fun _ s => more (at11308 s),
    illegal_message⟩, fun _ s => more (at11480 s)⟩

verify_pc 11484 .. 11488
verify_pc 11596

private theorem typeMismatch_message : Message 11492 11596 "Type mismatch".toUTF8.data.toList :=
  (join (b := 11540) (xs := "Type m".toUTF8.data.toList) (ys := "ismatch".toUTF8.data.toList)
    (by emit_bytes) (join (b := 11588) (xs := "ismatc".toUTF8.data.toList) (ys := "h".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)))

theorem typeMismatch : ErrorLabel .typeMismatch :=
  ⟨11596, ⟨fun _ s => more (at11484 s), fun _ s => more (at11488 s),
    typeMismatch_message⟩, fun _ s => more (at11596 s)⟩

theorem memory : ErrorLabel .memory :=
  ⟨11712, ⟨fun _ s => more (Diagnostic.at11600 s), fun _ s => more (Diagnostic.at11604 s),
    Diagnostic.memory_message⟩, fun _ s => more (Diagnostic.at11712 s)⟩

verify_pc 11716 .. 11720
verify_pc 11788

private theorem overflow_message : Message 11724 11788 "Overflow".toUTF8.data.toList :=
  (join (b := 11772) (xs := "Overfl".toUTF8.data.toList) (ys := "ow".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes))

theorem overflow : ErrorLabel .overflow :=
  ⟨11788, ⟨fun _ s => more (at11716 s), fun _ s => more (at11720 s),
    overflow_message⟩, fun _ s => more (at11788 s)⟩

verify_pc 11792 .. 11796
verify_pc 11840

private theorem stopped_message : Message 11800 11840 "Break".toUTF8.data.toList :=
  (by emit_bytes)

theorem stopped : ErrorLabel .stopped :=
  ⟨11840, ⟨fun _ s => more (at11792 s), fun _ s => more (at11796 s),
    stopped_message⟩, fun _ s => more (at11840 s)⟩

verify_pc 11844 .. 11848
verify_pc 11964

private theorem file_message : Message 11852 11964 "File not found".toUTF8.data.toList :=
  (join (b := 11900) (xs := "File n".toUTF8.data.toList) (ys := "ot found".toUTF8.data.toList)
    (by emit_bytes) (join (b := 11948) (xs := "ot fou".toUTF8.data.toList) (ys := "nd".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)))

theorem file : ErrorLabel .file :=
  ⟨11964, ⟨fun _ s => more (at11844 s), fun _ s => more (at11848 s),
    file_message⟩, fun _ s => more (at11964 s)⟩

end Messages

theorem label {d} (ne : d ≠ Spec.Diagnostic.syntaxError) : ErrorLabel d := by
  cases d
  · contradiction
  · exact Messages.missing
  · exact Messages.undefinedLine
  · exact Messages.illegal
  · exact Messages.typeMismatch
  · exact Messages.memory
  · exact Messages.overflow
  · exact Messages.stopped
  · exact Messages.file

end GWBasic.Proofs.Interactive.Entry.Flow
