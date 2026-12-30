import GWBasic.Proofs.Text.Shared

/-! The comparisons emitted by Interpreter.recognise, including
the branches from each partial match to the next keyword. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Names

set_option maxHeartbeats 12000000

verify_pc L.matchKeyword_4 .. L.matchKeyword_132
verify_pc L.scan_after_PRINT .. L.scan_after_PRINT_108
verify_pc L.scan_after_GOTO .. L.scan_after_GOTO_88
verify_pc L.scan_after_RUN .. L.scan_after_RUN_108
verify_pc L.scan_after_LIST .. L.scan_after_LIST_88
verify_pc L.scan_after_NEW .. L.scan_after_NEW_108
verify_pc L.scan_after_EDIT .. L.scan_after_EDIT_88
verify_pc L.scan_after_CLS .. L.scan_after_CLS_88
verify_pc L.scan_after_END .. L.scan_after_END_88
verify_pc L.scan_after_REM .. L.scan_after_REM_108
verify_pc L.scan_after_STOP .. L.scan_after_STOP_108
verify_pc L.scan_after_DATA .. L.scan_after_DATA_88
verify_pc L.scan_after_LET .. L.scan_after_LET_108
verify_pc L.scan_after_CINT .. L.scan_after_CINT_108
verify_pc L.scan_after_CSNG .. L.scan_after_CSNG_108
verify_pc L.scan_after_CDBL .. L.scan_after_CDBL_148

verify_pc L.scan_after_SYSTEM .. L.scan_after_SYSTEM_88
verify_pc L.scan_after_FOR .. L.scan_after_FOR_108
verify_pc L.scan_after_NEXT .. L.scan_after_NEXT_128
verify_pc L.scan_after_INPUT .. L.scan_after_INPUT_68
verify_pc L.scan_after_IF .. L.scan_after_IF_128
verify_pc L.scan_after_GOSUB .. L.scan_after_GOSUB_148
verify_pc L.scan_after_RETURN .. L.scan_after_RETURN_108
verify_pc L.scan_after_ELSE .. L.scan_after_ELSE_68
verify_pc L.scan_after_TO .. L.scan_after_TO_108
verify_pc L.scan_after_THEN .. L.scan_after_THEN_108
verify_pc L.scan_after_STEP .. L.scan_after_STEP_88

end Names
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
