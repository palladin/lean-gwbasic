module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Native.Process
public import GWBasic.AArch64.Native.Devices

@[expose] public section

namespace GWBasic.AArch64.Native

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- INKEY$ polls without entering the line editor. X0 is a byte, 256
for idle, or 257 for closed. A pipe supplies an idle poll between keys,
so a keyboard drain loop cannot discard an entire scripted session. -/
def pollKey : Kraken.AArch64.Program := ⸨prog|
host_inkey:⸩ ++ save ++ ⸨prog|
  bl flush_output
  ldr x0, [x26, #152]
  cbnz x0, poll_tty
  ldr x0, [x26, #448]
  cbnz x0, poll_pipe
  bl setup_terminal
  cbnz w0, poll_end
  ldr x0, [x26, #152]
  cbnz x0, poll_tty
  mov x0, #1
  str x0, [x26, #448]
  b poll_idle
poll_pipe:
  str xzr, [x26, #448]
  b poll_read
poll_tty:
  movz x0, #1, lsl #32
  str x0, [x26, #360]
  add x0, x26, #360
  mov x1, #1
  mov x2, #5
  bl _poll
  cmp w0, #0
  b.le poll_idle
poll_read:
  mov x0, #0
  add x1, x26, #352
  mov x2, #1
  bl _read
  cmp x0, #1
  b.ne poll_end
  ldrb w0, [x26, #352]
  ldr x1, [x26, #176]
  str xzr, [x26, #176]
  cmp w0, #10
  b.ne poll_byte
  cbnz x1, poll_read
  mov x0, #13
poll_byte:
  cmp w0, #3
  b.eq poll_end
  cmp w0, #4
  b.eq poll_end
  b poll_return
poll_idle:
  mov x0, #256
  b poll_return
poll_end:
  mov x0, #257
poll_return:
  str x0, [sp]⸩ ++ restore ++ ⸨prog|
  ret⸩

/-- Flush the echo before blocking. Map CR, LF and CRLF to one Enter.
Return 256 on EOF. The editor owns the line, including an EDIT prefill. -/
def keyboard : Kraken.AArch64.Program := ⸨prog|
_read_key:
  str xzr, [x26, #448]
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
  cmp x23, #2
  b.cc key_next
  ldrb w0, [x24]
  cmp w0, #79
  b.eq key_ss3
  ldrb w0, [x24, #1]
  cmp w0, #91
  b.eq key_linux
  cmp x23, #4
  b.ne key_next
  cmp w0, #49
  b.ne key_next
  ldrb w0, [x24, #3]
  cmp w0, #126
  b.ne key_next
  ldrb w0, [x24, #2]
  sub w0, w0, #49
  b key_function
key_ss3:
  cmp x23, #2
  b.ne key_next
  ldrb w0, [x24, #1]
  sub w0, w0, #80
  b key_function
key_linux:
  cmp x23, #3
  b.ne key_next
  ldrb w0, [x24, #2]
  sub w0, w0, #65
key_function:
  cbz w0, key_list
  cmp w0, #1
  b.eq key_run
  cmp w0, #2
  b.eq key_load
  cmp w0, #3
  b.ne key_next
  adr x0, save_keys
  b key_expand
key_load:
  adr x0, load_keys
  b key_expand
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

def keys (shortcut : String → String) : Kraken.AArch64.Program :=
  cstring "list_keys" (shortcut "OP") ++ cstring "run_keys" (shortcut "OQ") ++
  cstring "load_keys" (shortcut "OR") ++ cstring "save_keys" (shortcut "OS")

end GWBasic.AArch64.Native
