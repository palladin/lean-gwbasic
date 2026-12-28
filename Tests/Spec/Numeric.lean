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

-- Printed values alone cannot distinguish a fitting integer from a
-- promoted single. Check both outcomes with −32768 on the right.
example : Value.binary .plus (.integer 40) (.integer 2) = (.integer 42,false) := by decide +kernel
example : Value.binary .plus (.integer 32767) (.integer 1) =
    (.single ⟨0x90000000⟩,false) := by decide +kernel
example : Value.binary .minus (.integer (-32768)) (.integer (-32768)) =
    (.integer 0,false) := by decide +kernel
example : Value.binary .minus (.integer (-1)) (.integer (-32768)) =
    (.integer 32767,false) := by decide +kernel
example : Value.binary .minus (.integer 0) (.integer (-32768)) =
    (.single ⟨0x90000000⟩,false) := by decide +kernel
example : Value.binary .minus (.integer (-32767)) (.integer 1) =
    (.integer (-32768),false) := by decide +kernel

-- Ties at 2^24, mixed-precision cancellation and signed saturation.
example : Value.binary .plus (.single ⟨0x99000000⟩) (.integer 1) =
    (.single ⟨0x99000000⟩,false) := by decide +kernel
example : Value.binary .plus (.single ⟨0x99000000⟩) (.integer 3) =
    (.single ⟨0x99000002⟩,false) := by decide +kernel
example : Value.binary .minus (.double ⟨0x9900000080000000⟩) (.single ⟨0x99000000⟩) =
    (.double ⟨0x8100000000000000⟩,false) := by decide +kernel
example : Value.binary .plus (.double ⟨0xffffffffffffffff⟩) (.double ⟨0xffffffffffffffff⟩) =
    (.double ⟨0xffffffffffffffff⟩,true) := by decide +kernel

-- Multiplication keeps fitting integers, promotes overflow and widens mixed inputs.
example : Value.binary .times (.integer (-256)) (.integer 128) =
    (.integer (-32768),false) := by decide +kernel
example : Value.binary .times (.integer (-32768)) (.integer (-1)) =
    (.single ⟨0x90000000⟩,false) := by decide +kernel
example : Value.binary .times (.integer (-32768)) (.integer (-32768)) =
    (.single ⟨0x9f000000⟩,false) := by decide +kernel
example : Value.binary .times (.single ⟨0x81c00000⟩) (.double ⟨0x8240000000000000⟩) =
    (.double ⟨0x8390000000000000⟩,false) := by decide +kernel
-- The low guard digit of 134373385 is 9. Treating it as a half rounds down.
example : Value.binary .times (.integer 16385) (.integer 8201) =
    (.single ⟨0x9c002600⟩,false) := by decide +kernel
-- The low bit in 16777217² survives a full-width double product.
example : Value.binary .times (.double ⟨0x9900000080000000⟩) (.double ⟨0x9900000080000000⟩) =
    (.double ⟨0xb100000100000080⟩,false) := by decide +kernel
example : Value.binary .times (.double ⟨0xff7fffffffffffff⟩) (.integer (-2)) =
    (.double ⟨0xffffffffffffffff⟩,true) := by decide +kernel
example : Value.binary .times (.double ⟨0x5000000000000000⟩) (.double ⟨0x5000000000000000⟩) =
    (.double ⟨0⟩,false) := by decide +kernel
example : Value.binary .times (.single ⟨0x50000000⟩) (.single ⟨0x50000000⟩) =
    (.single ⟨0x1f000000⟩,false) := by decide +kernel

#guard tokenize "32768;16777217" ==
  [.numeric (.single ⟨0x90000000⟩), .char ';', .numeric (.double ⟨0x9900000080000000⟩)]
#guard expand (tokenize "?1.5!;1.25#;0.1;3.40#;32768;12345678!;1E-9;1D22") ==
  "PRINT 1.5;1.25#;.1;3.4#;32768!;1.234568E+07;1E-09;1D+22"

end GWBasic.Spec.Tests
