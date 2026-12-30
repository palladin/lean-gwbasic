module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Format
public import Kraken.AArch64.Semantics
public import GWBasic.Core.DiskTokens

@[expose] public section

namespace GWBasic.AArch64.Native

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- An unprotected DOS file starts with FF. Read one linked line at
a time and feed the same line buffer and submit vector as the editor.
X21 and X22 are the cursor and end of the 4 KiB input block. -/
def diskInput : Kraken.AArch64.Program := ⸨prog|
disk_start:
  str x0, [x26, #504]
disk_row:
  bl disk_word
  cbz w0, disk_done
  bl disk_word
  mov x3, x0
  bl disk_decimal
  mov x0, #32
  bl disk_append
disk_next:
  bl disk_read
  cbz w0, file_line
  cmp w0, #32
  b.cc short_number
  cmp w0, #127
  b.cs disk_token
  bl disk_append
  b disk_next
disk_token:
  cmp w0, #161
  b.ne extended_token
  sub x1, x19, #1
  ldrb w2, [x1]
  cmp w2, #58
  b.ne extended_token
  mov x19, x1
extended_token:
  cmp w0, #253
  b.cc spell_token
  mov w3, w0
  bl disk_read
  add w0, w0, w3, lsl #8
  b spell_token
disk_done:
  mov x0, #1
  str x0, [x26, #48]
  b file_resume
disk_append:
  cmp x19, x20
  b.cs file_overflow
  strb w0, [x19]
  add x19, x19, #1
  ret
disk_word:
  mov x24, x30
  bl disk_read
  mov x1, x0
  bl disk_read
  add x0, x1, x0, lsl #8
  ret x24
disk_read:
  cmp x21, x22
  b.cc disk_buffered
  sub sp, sp, #48
  stp x1, x2, [sp]
  stp x3, x4, [sp, #16]
  stp x29, x30, [sp, #32]
  add x29, sp, #32
  ldr x0, [x26, #120]
  mov x1, x23
  mov x2, #4096
  bl _read
  ldp x1, x2, [sp]
  ldp x3, x4, [sp, #16]
  ldp x29, x30, [sp, #32]
  add sp, sp, #48
  cmp x0, #0
  b.lt io_error
  b.eq disk_invalid
  mov x22, x0
  mov x21, #0
disk_buffered:
  ldrb w0, [x23, x21]
  add x21, x21, #1
  ret
disk_invalid:
  adr x2, disk_message
  b file_error⸩

/-- The on-disk token numbers differ from the workspace encoding. -/
def spellTokens : Kraken.AArch64.Program :=
  ⸨prog| spell_token:⸩ ++
  Core.diskTokens.flatMap (fun (n, spelling) =>
    let next := "token_after_" ++ toString n
    ⸨prog|
      movz w1, #❰Int64.ofNat n❱
      cmp w0, w1
      b.ne ❰next❱⸩ ++
    spelling.toUTF8.data.toList.flatMap (fun (b : UInt8) => ⸨prog|
      movz w0, #❰Int64.ofNat b.toNat❱
      bl disk_append⸩) ++ ⸨prog|
      b disk_next
    ❰next❱:⸩) ++
  ⸨prog| b disk_invalid⸩

def diskIntegers : Kraken.AArch64.Program := ⸨prog|
short_number:
  cmp w0, #29
  b.eq disk_single
  cmp w0, #31
  b.eq disk_double
  cmp w0, #15
  b.eq disk_byte
  cmp w0, #11
  b.eq disk_octal
  cmp w0, #12
  b.eq disk_hex
  cmp w0, #14
  b.eq disk_unsigned
  cmp w0, #28
  b.eq disk_signed
  sub w3, w0, #17
  cmp w3, #10
  b.hi disk_invalid
  b append_decimal
disk_signed:
  bl disk_word
  mov x3, x0
  tst w3, #32768
  b.eq append_decimal
  mov w0, #45
  bl disk_append
  mov w0, #65536
  sub w3, w0, w3
  b append_decimal
disk_byte:
  bl disk_read
  b disk_value
disk_unsigned:
  bl disk_word
disk_value:
  mov x3, x0
append_decimal:
  bl disk_decimal
  b disk_next
disk_octal:
  mov w2, #79
  mov x3, #8
  b disk_radix
disk_hex:
  mov w2, #72
  mov x3, #16
disk_radix:
  mov w0, #38
  bl disk_append
  mov w0, w2
  bl disk_append
  bl disk_word
  mov x5, x3
  mov x3, x0
  bl disk_magnitude
  b disk_next
disk_decimal:
  mov x5, #10
disk_magnitude:
  mov x28, x30
  mov x6, #1
  udiv x7, x3, x5
disk_power:
  cmp x6, x7
  b.hi disk_digit
  mul x6, x6, x5
  b disk_power
disk_digit:
  udiv x0, x3, x6
  msub x3, x0, x6, x3
  cmp x0, #10
  b.cc disk_ascii
  add x0, x0, #7
disk_ascii:
  add x0, x0, #48
  bl disk_append
  udiv x6, x6, x5
  cbnz x6, disk_digit
  ret x28⸩

/-- Reuse LIST's MBF formatter, including precision suffixes. -/
def diskFloats : Kraken.AArch64.Program := ⸨prog|
disk_single:
  mov x4, #4
  b disk_float
disk_double:
  mov x4, #8
disk_float:
  mov x3, #65000
  add x2, x3, x4
disk_mantissa:
  bl disk_read
  strb w0, [x25, x3]
  add x3, x3, #1
  cmp x3, x2
  b.cc disk_mantissa
  stp x21, x22, [x26, #136]
  mov x24, x19
  mov x19, #65000
  mov x15, x4
  bl readPacked
  mov x7, #1
  bl format
  mov x19, x24
  add x20, x25, #255
  cbz x23, disk_digits
  mov w0, #45
  bl disk_append
disk_digits:
  movz x3, #❰Interpreter.formatStart❱
disk_copy:
  ldrb w0, [x25, x3]
  bl disk_append
  add x3, x3, #1
  sub x6, x6, #1
  cbnz x6, disk_copy
  ldp x21, x22, [x26, #136]
  add x23, x26, #1, lsl #12
  b disk_next⸩

def disk := diskInput ++ spellTokens ++ diskIntegers ++ diskFloats

end GWBasic.AArch64.Native
