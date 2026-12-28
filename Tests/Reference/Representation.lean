import Reference.AArch64.Representation
import Tests.Reference.Syntax

namespace GWBasic.Reference.Tests

open GWBasic.Reference.AArch64

-- Check the bytes independently of the decoder, including the sign bit.
private def signed : Listing := .ofList [(0x0102030405060708, .print (.literal (-2)))]
private def expected : List UInt8 := [
  8, 7, 6, 5, 4, 3, 2, 1,
  1, 0, 0, 0, 0, 0, 0, 0,
  0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff
]

#guard (encode signed).toOption.map (·.data.toList) == some expected
#guard decode? expected.toByteArray == some signed

private def loopImage := pack [⟨10, 1, 42⟩, ⟨20, 2, 10⟩]
#guard (encode printLoop).toOption == some loopImage
#guard loopImage.size == 48
#guard readAt? loopImage 0 == some ⟨10, 1, 42⟩
#guard readAt? loopImage 24 == some ⟨20, 2, 10⟩
#guard (readAt? loopImage 48).isNone
#guard (encode printThenEnd).toOption == some (pack [⟨10, 1, 42⟩, ⟨20, 3, 0⟩])

private def roundTrip (program : Listing) : Bool :=
  ((encode program).toOption.bind decode?) == some program

#guard roundTrip (.ofList [])
#guard roundTrip selfJump
#guard roundTrip variableCopy
#guard roundTrip compound
#guard roundTrip (.ofLines [(0, [.skip, .invalid .syntaxError, .invalid .missingOperand])])
#guard (List.finRange 26).all fun v =>
  roundTrip (.ofList [(10, .assign v (.literal (-2^63))), (20, .assign 25 (.variable v)),
                      (30, .print (.variable v)), (40, .assign v (.literal (2^63 - 1)))])
#guard (Record.ofLine (10, .assign 0 (.literal 42))).toOption == some ⟨10, 0x805, 42⟩
#guard (Record.ofLine (20, .assign 1 (.variable 0))).toOption == some ⟨20, 0x80e, 0x800⟩
#guard (Record.ofLine (30, .print (.variable 25))).toOption == some ⟨30, 4, 0x8c8⟩
#guard !(encode (.ofList [(10, .assign 0 (.literal (2^63)))])).isOk
#guard !(encode (.ofList [(10, .assign 0 (.literal (-2^63 - 1)))])).isOk
#guard roundTrip (.ofList [(10, .goto 99)])
#guard roundTrip (.ofList [(0, .print (.literal (-2^63))), (1, .print (.literal (2^63 - 1))),
                          (2^64 - 1, .goto (2^64 - 1))])

example : encode (.ofList [(2^64, .endProgram)]) = .error (.lineOutOfRange (2^64)) := rfl
example : encode (.ofList [(5, .goto (2^64))]) = .error (.targetOutOfRange 5 (2^64)) := rfl
example : encode (.ofList [(5, .print (.literal (2^63)))]) = .error (.valueOutOfRange 5 (2^63)) := rfl
example : encode (.ofList [(5, .print (.literal (-2^63 - 1)))]) =
    .error (.valueOutOfRange 5 (-2^63 - 1)) := rfl

-- Decode the entire word, including its high bits.
#guard Opcode.decode? 1 == some .print
#guard Opcode.decode? 2 == some .goto
#guard Opcode.decode? 3 == some .endProgram
#guard (Opcode.decode? 0x100000001).isNone

-- Reject partial records, unknown tags, nonzero END operands and invalid line order.
#guard (decode? (expected.drop 1).toByteArray).isNone
#guard (decode? (expected ++ [0]).toByteArray).isNone
#guard (decode? (pack [⟨10, 0, 0⟩])).isNone
#guard (decode? (pack [⟨10, 3, 1⟩])).isNone
#guard decode? (pack [⟨10, 1, 1⟩, ⟨10, 3, 0⟩]) ==
  some (.ofLines [(10, [.print (.literal 1), .endProgram])])
#guard (decode? (pack [⟨10, 7, 42⟩])).isNone
#guard (decode? (pack [⟨10, 8, 999⟩])).isNone
#guard (decode? (pack [⟨20, 1, 1⟩, ⟨10, 3, 0⟩])).isNone

-- Reject unaligned and out-of-bank addresses, including a target inside the listing.
#guard (decode? (pack [⟨10, 4, 0x801⟩])).isNone
#guard (decode? (pack [⟨10, 0x805, 0⟩, ⟨20, 0x80e, 0x8d0⟩])).isNone
#guard (decode? (pack [⟨10, 0x1005, 42⟩])).isNone
#guard (decode? (pack [⟨10, 0x801, 42⟩])).isNone

end GWBasic.Reference.Tests
