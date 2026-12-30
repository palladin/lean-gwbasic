module

import Kraken.AArch64.Parser
public import Kraken.AArch64.Semantics

@[expose] public section

namespace GWBasic.AArch64.Native

open Kraken.AArch64 Kraken.AArch64.Parser

/-- X0 carries the byte. Darwin preserves X19 through X28. Protect
the remaining live registers and X30 around each host call. -/
def save : Kraken.AArch64.Program := ⸨prog|
  sub sp, sp, #160
  stp x0, x1, [sp]
  stp x2, x3, [sp, #16]
  stp x4, x5, [sp, #32]
  stp x6, x7, [sp, #48]
  stp x8, x9, [sp, #64]
  stp x10, x11, [sp, #80]
  stp x12, x13, [sp, #96]
  stp x14, x15, [sp, #112]
  stp x16, x17, [sp, #128]
  stp x29, x30, [sp, #144]
  add x29, sp, #144⸩

/-- Restoring registers leaves the host result's condition flags intact. -/
def restore : Kraken.AArch64.Program := ⸨prog|
  ldp x0, x1, [sp]
  ldp x2, x3, [sp, #16]
  ldp x4, x5, [sp, #32]
  ldp x6, x7, [sp, #48]
  ldp x8, x9, [sp, #64]
  ldp x10, x11, [sp, #80]
  ldp x12, x13, [sp, #96]
  ldp x14, x15, [sp, #112]
  ldp x16, x17, [sp, #128]
  ldp x29, x30, [sp, #144]
  add sp, sp, #160⸩

/-- No host call at a statement boundary. A bounded file decrements its
counter. A terminal checks the word set by the SIGINT handler. X27 is
scratch between workspace accesses. -/
def poll : Kraken.AArch64.Program := ⸨prog|
host_tick:
  ldr x27, [x26, #80]
  cbz x27, host_listing
  ldr x27, [x26, #72]
  cbz x27, statement_limit
  sub x27, x27, #1
  str x27, [x26, #72]
  ret
host_listing:
  ldr x27, [x26, #392]
  cbnz x27, no_break
  ldr x27, [x26, #64]
  ldr w27, [x27]
  cbz w27, no_break
  ldr x27, [x26, #64]
  str wzr, [x27]
  b Linterrupt
no_break:
  ret
host_edit:
  ldr x27, [x26, #16]
  cbnz x27, Laccept
  str xzr, [x26, #24]
  ret
host_prompt:
  ldr x27, [x26, #392]
  cmp x27, #2
  b.eq saved_text
  cmp x27, #3
  b.eq load_diagnostic
  ldr x27, [x26, #16]
  cbnz x27, Laccept
  ret
host_integer:
  ldr x27, [x26, #16]
  str x27, [x26, #104]
  ret
host_diagnostic:
  ldr x27, [x26, #392]
  cmp x27, #1
  b.ne report_diagnostic
  mov x27, #3
  str x27, [x26, #392]
  ret
report_diagnostic:
  ldr x27, [x26, #16]
  cbz x27, no_break
  sub sp, sp, #16
  stp x29, x30, [sp]
  mov x29, sp
  bl flush_output
  mov x27, #1
  str x27, [x26, #96]
  ldp x29, x30, [sp]
  add sp, sp, #16
  ret⸩

/-- Buffer terminal output through the next newline or keyboard read.
File output drops CR and the padding around a single integer. EDIT also
copies bytes into the line buffer until its 255-byte limit. -/
def output : Kraken.AArch64.Program := ⸨prog|
_put_byte:
host_put:
  ldr x27, [x26, #392]
  cmp x27, #1
  b.eq put_done
  cmp x27, #2
  b.eq save_byte
  ldr x27, [x26, #16]
  cbnz x27, file_put
  ldr x27, [x26, #24]
  cmp x27, #256
  b.eq append_byte
  cmp x27, #255
  b.eq put_done
  strb w0, [x25, x27]
  add x27, x27, #1
  str x27, [x26, #24]
  b append_byte
file_put:
  cmp w0, #13
  b.eq put_done
  cmp w0, #10
  b.ne file_padding
  str xzr, [x26, #104]
  b append_byte
file_padding:
  cmp w0, #32
  b.ne append_byte
  ldr x27, [x26, #104]
  cbnz x27, put_done
append_byte:
  ldr x27, [x26, #112]
  add x27, x26, x27
  strb w0, [x27, #512]
  sub x27, x27, x26
  add x27, x27, #1
  str x27, [x26, #112]
  cmp x27, #2048
  b.eq flush_output
  cmp w0, #10
  b.ne put_done
  ldr x27, [x26, #16]
  cbz x27, flush_output
put_done:
  ret⸩

/-- Darwin write may consume only a prefix. Preserve the interpreter's
registers only on a buffer flush or a screen clear. -/
def flush : Kraken.AArch64.Program := ⸨prog|
flush_output:
  ldr x27, [x26, #112]
  cbz x27, put_done⸩ ++ save ++ ⸨prog|
  sub sp, sp, #32
  stp x19, x20, [sp]
  str x21, [sp, #16]
  ldr x19, [x26, #392]
  cmp x19, #2
  b.ne flush_display
  ldr x19, [x26, #120]
  b flush_begin
flush_display:
  ldr x19, [x26, #96]
  add x19, x19, #1
flush_begin:
  add x20, x26, #512
  ldr x21, [x26, #112]
  str xzr, [x26, #112]
write_more:
  mov x0, x19
  mov x1, x20
  mov x2, x21
  bl _write
  cmp x0, #0
  b.lt write_error
  b.eq write_failed
  add x20, x20, x0
  sub x21, x21, x0
  cbnz x21, write_more
  b written
write_error:
  bl ___error
  ldr w0, [x0]
  cmp w0, #4
  b.eq write_more
write_failed:
  ldr x0, [x26, #392]
  cmp x0, #2
  b.ne display_failed
  str x0, [x26, #2608]
  b written
display_failed:
  mov x0, #1
  str x0, [x26, #96]
written:
  ldp x19, x20, [sp]
  ldr x21, [sp, #16]
  add sp, sp, #32⸩ ++ restore ++ ⸨prog|
  ret
host_clear:⸩ ++ save ++ ⸨prog|
  bl _clear_screen⸩ ++ restore ++ ⸨prog|
  ret⸩

def handlers := poll ++ output ++ flush

end GWBasic.AArch64.Native
