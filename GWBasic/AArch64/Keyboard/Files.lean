module

import Kraken.AArch64.Parser
public import Kraken.AArch64.Semantics

@[expose] public section

namespace GWBasic.AArch64.Keyboard.Files

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Classify a NUL-terminated prompt line at X0. Return the command in
X0 and the half-open filename range in X1 and X2. The routine neither
overwrites the input nor consumes registers holding the BASIC workspace. -/
def parser : Kraken.AArch64.Program := ⸨prog|
file_command:
  mov x1, x0
file_leading:
  ldrb w4, [x1]
  cmp w4, #32
  b.ne file_verb
  add x1, x1, #1
  b file_leading
file_verb:
  orr w4, w4, #32
  cmp w4, #108
  b.eq file_l
  cmp w4, #115
  b.ne file_ordinary
  ldrb w4, [x1, #1]
  orr w4, w4, #32
  cmp w4, #97
  b.ne file_ordinary
  ldrb w4, [x1, #2]
  orr w4, w4, #32
  cmp w4, #118
  b.ne file_ordinary
  mov w3, #2
  mov w5, #101
  b file_fourth
file_l:
  ldrb w4, [x1, #1]
  orr w4, w4, #32
  cmp w4, #111
  b.ne file_ordinary
  ldrb w4, [x1, #2]
  orr w4, w4, #32
  cmp w4, #97
  b.ne file_ordinary
  mov w3, #1
  mov w5, #100
file_fourth:
  ldrb w4, [x1, #3]
  orr w4, w4, #32
  cmp w4, w5
  b.ne file_ordinary
  add x1, x1, #4
  ldrb w4, [x1]
  cmp w4, #32
  b.ne file_boundary
file_before_quote:
  add x1, x1, #1
  ldrb w4, [x1]
  cmp w4, #32
  b.eq file_before_quote
  cbz w4, file_missing
  cmp w4, #34
  b.ne file_syntax
  b file_quoted
file_boundary:
  cbz w4, file_missing
  cmp w4, #34
  b.ne file_ordinary
file_quoted:
  add x1, x1, #1
  mov x2, x1
file_name_byte:
  ldrb w4, [x2]
  cbz w4, file_recognized
  cmp w4, #34
  b.eq file_closing
  add x2, x2, #1
  b file_name_byte
file_closing:
  mov x5, x2
file_after_quote:
  add x5, x5, #1
  ldrb w4, [x5]
  cmp w4, #32
  b.eq file_after_quote
  cbz w4, file_recognized
  cmp w3, #2
  b.ne file_syntax
  cmp w4, #44
  b.ne file_syntax
file_ascii_option:
  add x5, x5, #1
  ldrb w4, [x5]
  cmp w4, #32
  b.eq file_ascii_option
  orr w4, w4, #32
  cmp w4, #97
  b.ne file_syntax
file_after_option:
  add x5, x5, #1
  ldrb w4, [x5]
  cmp w4, #32
  b.eq file_after_option
  cbnz w4, file_syntax
file_recognized:
  cmp x1, x2
  b.eq file_bad_name
  mov w0, w3
  b file_parsed
file_ordinary:
  mov w0, #0
  b file_parsed
file_missing:
  mov w0, #3
  b file_parsed
file_bad_name:
  mov w0, #4
  b file_parsed
file_syntax:
  mov w0, #5
file_parsed:
  ret⸩

@[instance_reducible] def layout : Kraken.WellFormedLayout parser where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  alignSize _ := 0
  no_overflow := by decide
  unique_labels := by decide

def executable : Executable := layout.toLayout.apply parser

end GWBasic.AArch64.Keyboard.Files
