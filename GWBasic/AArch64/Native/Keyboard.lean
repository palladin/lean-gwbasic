module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Native.Process

@[expose] public section

namespace GWBasic.AArch64.Native

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Flush the echo before blocking. Map CR, LF and CRLF to one Enter.
Return 256 on EOF. The editor owns the line, including an EDIT prefill. -/
def keyboard : Kraken.AArch64.Program := ⸨prog|
_read_key:
  ldr x27, [x26, #80]
  cbz x27, read_key_start
  mov x28, x30
  bl host_tick
  mov x30, x28
read_key_start:
  sub sp, sp, #32
  stp x23, x24, [sp]
  stp x29, x30, [sp, #16]
  add x29, sp, #16
  bl flush_output
key_next:
  ldr x0, [x26, #64]
  ldr w0, [x0]
  cbnz w0, key_eof
  ldr x1, [x26, #192]
  cbz x1, key_erase
  ldrb w0, [x1]
  cbz w0, key_empty
  add x1, x1, #1
  str x1, [x26, #192]
  b key_done
key_empty:
  str xzr, [x26, #192]
key_erase:
  ldr x1, [x26, #184]
  cbz x1, key_pending
  sub x1, x1, #1
  str x1, [x26, #184]
  b key_backspace
key_pending:
  ldr x0, [x26, #200]
  str xzr, [x26, #200]
  cbnz w0, key_decode
  mov x0, #0
  add x1, x26, #352
  mov x2, #1
  bl _read
  cmp x0, #1
  b.ne key_eof
  ldrb w0, [x26, #352]
key_decode:
  ldr x1, [x26, #176]
  str xzr, [x26, #176]
  cmp w0, #13
  b.ne key_lf
  str x0, [x26, #176]
  b key_done
key_lf:
  cmp w0, #10
  b.ne key_control
  cbnz x1, key_next
  mov x0, #13
  b key_done
key_control:
  cmp w0, #3
  b.eq key_eof
  cmp w0, #4
  b.eq key_eof
  cmp w0, #8
  b.eq key_backspace
  cmp w0, #127
  b.eq key_backspace
  cmp w0, #27
  b.eq escape_key
  cmp w0, #32
  b.cc key_next
  cmp w0, #127
  b.cs key_next
  b key_done
key_backspace:
  mov x0, #8
  b key_done
key_eof:
  mov x0, #256
key_done:
  ldp x23, x24, [sp]
  ldp x29, x30, [sp, #16]
  add sp, sp, #32
  ret

escape_key:
  ldr x0, [x26, #152]
  cbz x0, erase_line
  mov x23, #0
  add x24, x26, #368
  movz x0, #1, lsl #32
  str x0, [x26, #360]
escape_next:
  add x0, x26, #360
  mov x1, #1
  mov x2, #15
  bl _poll
  cmp w0, #0
  b.le escape_end
  mov x0, #0
  add x1, x24, x23
  mov x2, #1
  bl _read
  cmp x0, #1
  b.ne escape_end
  ldrb w0, [x24, x23]
  cbnz x23, escape_byte
  cmp w0, #79
  b.eq escape_more
  cmp w0, #91
  b.eq escape_more
  str x0, [x26, #200]
  b erase_line
escape_byte:
  cmp x23, #1
  b.ne escape_final
  cmp w0, #91
  b.eq escape_more
escape_final:
  cmp w0, #64
  b.cc escape_more
  cmp w0, #126
  b.hi escape_more
  add x23, x23, #1
  b escape_end
escape_more:
  add x23, x23, #1
  cmp x23, #12
  b.cc escape_next
escape_end:
  cbz x23, erase_line
  strb wzr, [x24, x23]
  mov x0, x24
  adr x1, key_op
  bl _strcmp
  cbz w0, key_list
  mov x0, x24
  adr x1, key_11
  bl _strcmp
  cbz w0, key_list
  mov x0, x24
  adr x1, key_a
  bl _strcmp
  cbz w0, key_list
  mov x0, x24
  adr x1, key_oq
  bl _strcmp
  cbz w0, key_run
  mov x0, x24
  adr x1, key_12
  bl _strcmp
  cbz w0, key_run
  mov x0, x24
  adr x1, key_b
  bl _strcmp
  cbnz w0, key_next
key_run:
  adr x0, run_keys
  b key_expand
key_list:
  adr x0, list_keys
key_expand:
  str x0, [x26, #192]
  b key_next
erase_line:
  sub x0, x19, x21
  str x0, [x26, #184]
  b key_next⸩

def keys : Kraken.AArch64.Program :=
  cstring "key_op" "OP" ++ cstring "key_11" "[11~" ++ cstring "key_a" "[[A" ++
  cstring "key_oq" "OQ" ++ cstring "key_12" "[12~" ++ cstring "key_b" "[[B" ++
  cstring "list_keys" "LIST " ++ cstring "run_keys" "RUN\r"

end GWBasic.AArch64.Native
