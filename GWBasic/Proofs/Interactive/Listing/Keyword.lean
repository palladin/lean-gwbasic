import GWBasic.Proofs.Interactive.Listing.Row
import GWBasic.Proofs.Interactive.Display.Check

/-! The table of comparisons in listKeywords is followed here in
machine order. The selected branch emits the source spelling. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)
open Spec (Keyword Token)
open Display (Printable)
open Store (tag CodeOK)

namespace Listing

verify_pc L.listToken .. L.listToken_4
verify_pc L.listToken_48
verify_pc L.list_after_PRINT .. L.list_after_PRINT_4
verify_pc L.list_after_PRINT_40
verify_pc L.list_after_GOTO .. L.list_after_GOTO_4
verify_pc L.list_after_GOTO_32
verify_pc L.list_after_RUN .. L.list_after_RUN_4
verify_pc L.list_after_RUN_40
verify_pc L.list_after_LIST .. L.list_after_LIST_4
verify_pc L.list_after_LIST_32
verify_pc L.list_after_NEW .. L.list_after_NEW_4
verify_pc L.list_after_NEW_40
verify_pc L.list_after_EDIT .. L.list_after_EDIT_4
verify_pc L.list_after_EDIT_32
verify_pc L.list_after_CLS .. L.list_after_CLS_4
verify_pc L.list_after_CLS_32
verify_pc L.list_after_END .. L.list_after_END_4
verify_pc L.list_after_END_32
verify_pc L.list_after_REM .. L.list_after_REM_4
verify_pc L.list_after_REM_40
verify_pc L.list_after_STOP .. L.list_after_STOP_4
verify_pc L.list_after_STOP_40
verify_pc L.list_after_DATA .. L.list_after_DATA_4
verify_pc L.list_after_DATA_32
verify_pc L.list_after_LET .. L.list_after_LET_4
verify_pc L.list_after_LET_40
verify_pc L.list_after_CINT .. L.list_after_CINT_4
verify_pc L.list_after_CINT_40
verify_pc L.list_after_CSNG .. L.list_after_CSNG_4
verify_pc L.list_after_CSNG_40
verify_pc L.list_after_CDBL .. L.list_after_CDBL_4
verify_pc L.list_after_CDBL_56
verify_pc L.list_after_SYSTEM .. L.list_after_SYSTEM_4
verify_pc L.list_after_SYSTEM_32
verify_pc L.list_after_FOR .. L.list_after_FOR_4
verify_pc L.list_after_FOR_40
verify_pc L.list_after_NEXT .. L.list_after_NEXT_4
verify_pc L.list_after_NEXT_48
verify_pc L.list_after_INPUT .. L.list_after_INPUT_4
verify_pc L.list_after_INPUT_24
verify_pc L.list_after_IF .. L.list_after_IF_4
verify_pc L.list_after_IF_48
verify_pc L.list_after_GOSUB .. L.list_after_GOSUB_4
verify_pc L.list_after_GOSUB_56
verify_pc L.list_after_RETURN .. L.list_after_RETURN_4
verify_pc L.list_after_RETURN_40
verify_pc L.list_after_ELSE .. L.list_after_ELSE_4
verify_pc L.list_after_ELSE_24
verify_pc L.list_after_TO .. L.list_after_TO_4
verify_pc L.list_after_TO_40
verify_pc L.list_after_THEN .. L.list_after_THEN_4
verify_pc L.list_after_THEN_40
verify_pc L.list_after_STEP .. L.list_after_STEP_4
verify_pc L.list_after_STEP_32

def keywords : List Test.Case := [
  ⟨.eq, 145, pc%L.listToken_8⟩,
  ⟨.eq, 137, pc%L.list_after_PRINT_8⟩,
  ⟨.eq, 138, pc%L.list_after_GOTO_8⟩,
  ⟨.eq, 147, pc%L.list_after_RUN_8⟩,
  ⟨.eq, 148, pc%L.list_after_LIST_8⟩,
  ⟨.eq, 166, pc%L.list_after_NEW_8⟩,
  ⟨.eq, 192, pc%L.list_after_EDIT_8⟩,
  ⟨.eq, 129, pc%L.list_after_CLS_8⟩,
  ⟨.eq, 143, pc%L.list_after_END_8⟩,
  ⟨.eq, 144, pc%L.list_after_REM_8⟩,
  ⟨.eq, 132, pc%L.list_after_STOP_8⟩,
  ⟨.eq, 136, pc%L.list_after_DATA_8⟩,
  ⟨.eq, 216, pc%L.list_after_LET_8⟩,
  ⟨.eq, 217, pc%L.list_after_CINT_8⟩,
  ⟨.eq, 218, pc%L.list_after_CSNG_8⟩,
  ⟨.eq, 254, pc%L.list_after_CDBL_8⟩,
  ⟨.eq, 130, pc%L.list_after_SYSTEM_8⟩,
  ⟨.eq, 131, pc%L.list_after_FOR_8⟩,
  ⟨.eq, 133, pc%L.list_after_NEXT_8⟩,
  ⟨.eq, 139, pc%L.list_after_INPUT_8⟩,
  ⟨.eq, 141, pc%L.list_after_IF_8⟩,
  ⟨.eq, 142, pc%L.list_after_GOSUB_8⟩,
  ⟨.eq, 161, pc%L.list_after_RETURN_8⟩,
  ⟨.eq, 204, pc%L.list_after_ELSE_8⟩,
  ⟨.eq, 205, pc%L.list_after_TO_8⟩,
  ⟨.eq, 207, pc%L.list_after_THEN_8⟩,
  ⟨.eq, 243, pc%L.list_after_STEP_8⟩]

set_option maxHeartbeats 3500000 in
theorem testNames : Test.Chain .X1 pc%L.list_after_MOD pc%L.listToken keywords := by
  check_skip step%L.listToken step%L.listToken_4 pc%L.list_after_PRINT
  check_skip step%L.list_after_PRINT step%L.list_after_PRINT_4 pc%L.list_after_GOTO
  check_skip step%L.list_after_GOTO step%L.list_after_GOTO_4 pc%L.list_after_RUN
  check_skip step%L.list_after_RUN step%L.list_after_RUN_4 pc%L.list_after_LIST
  check_skip step%L.list_after_LIST step%L.list_after_LIST_4 pc%L.list_after_NEW
  check_skip step%L.list_after_NEW step%L.list_after_NEW_4 pc%L.list_after_EDIT
  check_skip step%L.list_after_EDIT step%L.list_after_EDIT_4 pc%L.list_after_CLS
  check_skip step%L.list_after_CLS step%L.list_after_CLS_4 pc%L.list_after_END
  check_skip step%L.list_after_END step%L.list_after_END_4 pc%L.list_after_REM
  check_skip step%L.list_after_REM step%L.list_after_REM_4 pc%L.list_after_STOP
  check_skip step%L.list_after_STOP step%L.list_after_STOP_4 pc%L.list_after_DATA
  check_skip step%L.list_after_DATA step%L.list_after_DATA_4 pc%L.list_after_LET
  check_skip step%L.list_after_LET step%L.list_after_LET_4 pc%L.list_after_CINT
  check_skip step%L.list_after_CINT step%L.list_after_CINT_4 pc%L.list_after_CSNG
  check_skip step%L.list_after_CSNG step%L.list_after_CSNG_4 pc%L.list_after_CDBL
  check_skip step%L.list_after_CDBL step%L.list_after_CDBL_4 pc%L.list_after_SYSTEM
  check_skip step%L.list_after_SYSTEM step%L.list_after_SYSTEM_4 pc%L.list_after_FOR
  check_skip step%L.list_after_FOR step%L.list_after_FOR_4 pc%L.list_after_NEXT
  check_skip step%L.list_after_NEXT step%L.list_after_NEXT_4 pc%L.list_after_INPUT
  check_skip step%L.list_after_INPUT step%L.list_after_INPUT_4 pc%L.list_after_IF
  check_skip step%L.list_after_IF step%L.list_after_IF_4 pc%L.list_after_GOSUB
  check_skip step%L.list_after_GOSUB step%L.list_after_GOSUB_4 pc%L.list_after_RETURN
  check_skip step%L.list_after_RETURN step%L.list_after_RETURN_4 pc%L.list_after_ELSE
  check_skip step%L.list_after_ELSE step%L.list_after_ELSE_4 pc%L.list_after_TO
  check_skip step%L.list_after_TO step%L.list_after_TO_4 pc%L.list_after_THEN
  check_skip step%L.list_after_THEN step%L.list_after_THEN_4 pc%L.list_after_STEP
  check_skip step%L.list_after_STEP step%L.list_after_STEP_4 pc%L.list_after_MOD
  exact .nil

def namePC : Keyword → Int64
  | .print => pc%L.listToken_8
  | .goTo => pc%L.list_after_PRINT_8
  | .run => pc%L.list_after_GOTO_8
  | .list => pc%L.list_after_RUN_8
  | .new => pc%L.list_after_LIST_8
  | .edit => pc%L.list_after_NEW_8
  | .cls => pc%L.list_after_EDIT_8
  | .finish => pc%L.list_after_CLS_8
  | .rem => pc%L.list_after_END_8
  | .stop => pc%L.list_after_REM_8
  | .data => pc%L.list_after_STOP_8
  | .letVar => pc%L.list_after_DATA_8
  | .cint => pc%L.list_after_LET_8
  | .csng => pc%L.list_after_CINT_8
  | .cdbl => pc%L.list_after_CSNG_8
  | .system => pc%L.list_after_CDBL_8
  | .forLoop => pc%L.list_after_SYSTEM_8
  | .nextLoop => pc%L.list_after_FOR_8
  | .input => pc%L.list_after_NEXT_8
  | .branch => pc%L.list_after_INPUT_8
  | .goSub => pc%L.list_after_IF_8
  | .returnSub => pc%L.list_after_GOSUB_8
  | .otherwise => pc%L.list_after_RETURN_8
  | .to => pc%L.list_after_ELSE_8
  | .thenDo => pc%L.list_after_TO_8
  | .stride => pc%L.list_after_THEN_8
  | .modulo => pc%L.list_after_STEP_8

theorem keywordBytePC (k : Keyword) :
    Test.select pc%L.list_after_MOD (CPU.widen (keywordByte k)) keywords = namePC k := by
  cases k <;> decide +kernel

set_option maxHeartbeats 5000000 in
theorem charPC : ∀ b : UInt8, b.toNat ≤ 126 →
    Test.select pc%L.list_after_MOD (CPU.widen b) keywords = pc%L.list_after_MOD := by decide +kernel

def Spells (k : Keyword) := ∃ pc, Message (namePC k) pc (encoded k.spelling) ∧
  ∀ gas s, segment (gas+1) pc s = segment gas pc%L.afterToken s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem spells (k : Keyword) : Spells k := by
  cases k with
  | print => exact ⟨pc%L.listToken_48, by emit_bytes, fun _ s => internal (step%L.listToken_48 s)⟩
  | goTo => exact ⟨pc%L.list_after_PRINT_40, by emit_bytes, fun _ s => internal (step%L.list_after_PRINT_40 s)⟩
  | run => exact ⟨pc%L.list_after_GOTO_32, by emit_bytes, fun _ s => internal (step%L.list_after_GOTO_32 s)⟩
  | list => exact ⟨pc%L.list_after_RUN_40, by emit_bytes, fun _ s => internal (step%L.list_after_RUN_40 s)⟩
  | new => exact ⟨pc%L.list_after_LIST_32, by emit_bytes, fun _ s => internal (step%L.list_after_LIST_32 s)⟩
  | edit => exact ⟨pc%L.list_after_NEW_40, by emit_bytes, fun _ s => internal (step%L.list_after_NEW_40 s)⟩
  | cls => exact ⟨pc%L.list_after_EDIT_32, by emit_bytes, fun _ s => internal (step%L.list_after_EDIT_32 s)⟩
  | finish => exact ⟨pc%L.list_after_CLS_32, by emit_bytes, fun _ s => internal (step%L.list_after_CLS_32 s)⟩
  | rem => exact ⟨pc%L.list_after_END_32, by emit_bytes, fun _ s => internal (step%L.list_after_END_32 s)⟩
  | stop => exact ⟨pc%L.list_after_REM_40, by emit_bytes, fun _ s => internal (step%L.list_after_REM_40 s)⟩
  | data => exact ⟨pc%L.list_after_STOP_40, by emit_bytes, fun _ s => internal (step%L.list_after_STOP_40 s)⟩
  | letVar => exact ⟨pc%L.list_after_DATA_32, by emit_bytes, fun _ s => internal (step%L.list_after_DATA_32 s)⟩
  | cint => exact ⟨pc%L.list_after_LET_40, by emit_bytes, fun _ s => internal (step%L.list_after_LET_40 s)⟩
  | csng => exact ⟨pc%L.list_after_CINT_40, by emit_bytes, fun _ s => internal (step%L.list_after_CINT_40 s)⟩
  | cdbl => exact ⟨pc%L.list_after_CSNG_40, by emit_bytes, fun _ s => internal (step%L.list_after_CSNG_40 s)⟩
  | system => exact ⟨pc%L.list_after_CDBL_56, by emit_bytes, fun _ s => internal (step%L.list_after_CDBL_56 s)⟩
  | forLoop => exact ⟨pc%L.list_after_SYSTEM_32, by emit_bytes, fun _ s => internal (step%L.list_after_SYSTEM_32 s)⟩
  | nextLoop => exact ⟨pc%L.list_after_FOR_40, by emit_bytes, fun _ s => internal (step%L.list_after_FOR_40 s)⟩
  | input => exact ⟨pc%L.list_after_NEXT_48, by emit_bytes, fun _ s => internal (step%L.list_after_NEXT_48 s)⟩
  | branch => exact ⟨pc%L.list_after_INPUT_24, by emit_bytes, fun _ s => internal (step%L.list_after_INPUT_24 s)⟩
  | goSub => exact ⟨pc%L.list_after_IF_48, by emit_bytes, fun _ s => internal (step%L.list_after_IF_48 s)⟩
  | returnSub => exact ⟨pc%L.list_after_GOSUB_56, by emit_bytes, fun _ s => internal (step%L.list_after_GOSUB_56 s)⟩
  | otherwise => exact ⟨pc%L.list_after_RETURN_40, by emit_bytes, fun _ s => internal (step%L.list_after_RETURN_40 s)⟩
  | «to» => exact ⟨pc%L.list_after_ELSE_24, by emit_bytes, fun _ s => internal (step%L.list_after_ELSE_24 s)⟩
  | thenDo => exact ⟨pc%L.list_after_TO_40, by emit_bytes, fun _ s => internal (step%L.list_after_TO_40 s)⟩
  | stride => exact ⟨pc%L.list_after_THEN_40, by emit_bytes, fun _ s => internal (step%L.list_after_THEN_40 s)⟩
  | modulo => exact ⟨pc%L.list_after_STEP_32, by emit_bytes, fun _ s => internal (step%L.list_after_STEP_32 s)⟩

theorem spelling_size (k : Keyword) : (encoded k.spelling).length ≤ 6 := by
  cases k <;> decide +kernel

theorem spelling_ok (k : Keyword) : Printable (encoded k.spelling) := by
  cases k <;> unfold Printable <;> decide +kernel

theorem writeName {s : CPU.State} {k : Keyword} (gas : Nat) (val : s.get .X1 = CPU.widen (keywordByte k)) :
    ∃ g t, gas ≤ g ∧ segment (gas+73) pc%L.listToken s =
      Trace.emit (encoded k.spelling) (segment g pc%L.afterToken t) ∧ Frame s t [.X0, .X30] := by
  obtain ⟨g, a, lo, fr, test⟩ := testNames.runSegment s (gas+19)
  rw [val, keywordBytePC] at test
  obtain ⟨pc, msg, back⟩ := spells k
  have := spelling_size k
  obtain ⟨u, rfl⟩ : ∃ u, g = u+1+3*(encoded k.spelling).length :=
    ⟨g-(1+3*(encoded k.spelling).length), by omega⟩
  obtain ⟨t, keep, out⟩ := msg.segment a (u+1)
  exact ⟨u, t, by omega, test.trans (out.trans (by rw [back])), (fr.weaken (by decide)).trans keep⟩

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
