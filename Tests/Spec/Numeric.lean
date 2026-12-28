import GWBasic.Spec.Batch

namespace GWBasic.Spec.Tests

open MBF

-- Check the actual MBF words, independently of decimal display.
example : decimal .single 32768 0 = (.single ⟨0x90000000⟩, false) := by decide +kernel
example : decimal .single 1 (-1) = (.single ⟨0x7d4ccccd⟩, false) := by decide +kernel
example : decimal .double 1 (-1) = (.double ⟨0x7d4ccccccccccccd⟩, false) := by decide +kernel
example : decimal .double 16777217 0 = (.double ⟨0x9900000080000000⟩, false) := by decide +kernel
example : decimal .single 1 (-39) = (.single ⟨0⟩, false) := by decide +kernel
example : decimal .double 1 39 = (.double ⟨0xff7fffffffffffff⟩, true) := by decide +kernel

-- A forced single truncates the coefficient. Converting a double instead
-- rounds to the nearest even significand when the guard byte is 128.
example : decimal .single 16777219 0 = (.single ⟨0x99000001⟩, false) := by decide +kernel
example : (Value.double ⟨0x9900000080000000⟩).convert .single =
    some (.single ⟨0x99000000⟩) := by decide +kernel
example : (Value.double ⟨0x9900000180000000⟩).convert .single =
    some (.single ⟨0x99000002⟩) := by decide +kernel
example : (Value.double ⟨0x81ffffff80000000⟩).convert .single =
    some (.single ⟨0x82800000⟩) := by decide +kernel
example : (Value.double ⟨0xffffffffffffffff⟩).coerceTo .single =
    .overflow (.ok (.single ⟨0xffffffff⟩)) := by decide +kernel

example : (Value.single ⟨0x82a00000⟩).convert .integer =
    some (.integer (-3)) := by decide +kernel
example : (Value.integer (-32768)).negate = .single ⟨0x90000000⟩ := by decide +kernel
example : (Value.single ⟨0x90000000⟩).convert .integer = none := by decide +kernel
example : (Value.single ⟨0x90800000⟩).convert .integer =
    some (.integer (-32768)) := by decide +kernel

#guard tokenize "32768;16777217" ==
  [.numeric (.single ⟨0x90000000⟩), .char ';', .numeric (.double ⟨0x9900000080000000⟩)]
#guard expand (tokenize "?1.5!;1.25#;0.1;3.40#;32768;12345678!;1E-9;1D22") ==
  "PRINT 1.5;1.25#;.1;3.4#;32768!;1.234568E+07;1E-09;1D+22"

end GWBasic.Spec.Tests
