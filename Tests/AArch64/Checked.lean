import GWBasic.AArch64.Checked

namespace GWBasic.Tests

-- The safety check looks at actual Kraken operands and label addresses.
private def supported (ins : Kraken.AArch64.Instr) : Bool := AArch64.supported AArch64.program 0 ins
#guard AArch64.checkedProgram.isOk
#guard !supported ⟨.W64, .B (.label "unknown_label")⟩
#guard !supported ⟨.W64, .MOVZ .X30 (.int64 1) .LSL0⟩
#guard !supported ⟨.W64, .RET .X2⟩
#guard !supported ⟨.W64, .MOVZ .X25 (.int64 0) .LSL0⟩
#guard supported ⟨.W64, .RET .X28⟩

-- An unconditional branch may occupy the last slot. A call must also
-- leave a valid return address, and every destination must be aligned.
private abbrev target (pc : Int64) : Kraken.Labels := ⟨fun _ => some pc⟩

#guard AArch64.Machine.admissible (target 0) 2 1 ⟨.W64, .B (.label "start")⟩
#guard !AArch64.Machine.admissible (target 0) 2 1 ⟨.W64, .BL (.label "start")⟩
#guard !AArch64.Machine.admissible (target 2) 2 0 ⟨.W64, .B (.label "unaligned")⟩
#guard !AArch64.Machine.admissible (target 8) 2 0 ⟨.W64, .B (.label "past_end")⟩

end GWBasic.Tests
