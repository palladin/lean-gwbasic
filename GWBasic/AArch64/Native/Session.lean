module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Keyboard.Code
public import GWBasic.AArch64.Interpreter.TextMode
public import GWBasic.AArch64.Native.Devices
public import GWBasic.AArch64.Native.Disk
public import GWBasic.AArch64.Native.Screen
public import GWBasic.AArch64.Native.Keyboard
public import GWBasic.AArch64.Native.ProgramFile

@[expose] public section

namespace GWBasic.AArch64.Native

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The keyboard edits page zero of the workspace directly. X9 (current
line) and X11 (end of program) survive all input through the device area. -/
def session (banner : List UInt8) : Kraken.AArch64.Program := ⸨prog|
_gwbasic:
  mov x21, x25
  add x22, x21, #255
  adr x20, Lbanner
  add x19, x20, #❰Int64.ofNat banner.length❱
  b startup

Leditor_ready:
  ldr x27, [x26, #80]
  cbz x27, submit_editor
  bl host_tick
submit_editor:
  strb wzr, [x19]
  ldr x0, [x26, #16]
  cbnz x0, submit_row
  ldrb w0, [x25, #876]
  cbnz w0, submit_row
  mov x0, x25
  bl file_command
  cbnz w0, prompt_file
  b submit_row

Laccept:
  stp x9, x11, [x26]
  ldr x0, [x26, #392]
  cbnz x0, file_resume
  ldp x0, x1, [x26, #16]
  cbz x0, resume_editor
  ldrb w2, [x25, #876]
  cbz w2, file_accepted
  ldr x2, [x26, #152]
  cbnz x2, resume_editor
  bl setup_terminal
  cbnz w0, terminal_error
  ldr x1, [x26, #24]
resume_editor:
  mov x21, x25
  add x22, x21, #255
  mov x19, x21
  cmp x1, #256
  b.eq editing
  add x19, x21, x1
  mov x1, #256
  str x1, [x26, #24]
  b editing⸩

/-- Feed each numbered row through the very same submit vector, then
type RUN into the buffer. CRLF counts as one row and ^Z ends the listing. -/
def fileInput : Kraken.AArch64.Program := ⸨prog|
file_start:
file_row:
  ldp x21, x22, [x26, #136]
  add x23, x26, #1, lsl #12
  ldr x0, [x26, #32]
  add x0, x0, #1
  str x0, [x26, #32]
  mov x19, x25
  add x20, x25, #255
  ldr x0, [x26, #504]
  cbnz x0, disk_row
file_next:
  cmp x21, x22
  b.cc file_buffered
  ldr x0, [x26, #120]
  mov x1, x23
  mov x2, #4096
  bl _read
  cmp x0, #0
  b.lt source_read_error
  b.eq file_eof
  mov x22, x0
  mov x21, #0
file_buffered:
  ldrb w0, [x23, x21]
  add x21, x21, #1
  cmp w0, #255
  b.ne file_cr
  ldr x1, [x26, #392]
  cbnz x1, file_invalid
  ldr x1, [x26, #32]
  cmp x1, #1
  b.ne file_invalid
  cmp x19, x25
  b.eq disk_start
  b file_invalid
file_cr:
  ldr x1, [x26, #40]
  str xzr, [x26, #40]
  cmp w0, #10
  b.ne file_char
  cbnz x1, file_next
  b file_line
file_char:
  cmp w0, #26
  b.eq file_end
  cmp w0, #13
  b.ne file_append
  str x0, [x26, #40]
  b file_line
file_append:
  cmp x19, x20
  b.eq file_overflow
  cmp w0, #9
  b.ne file_store
  mov w0, #32
file_store:
  ldr x1, [x26, #392]
  cbz x1, file_store_byte
  cmp w0, #32
  b.cc file_invalid
  cmp w0, #127
  b.cs file_invalid
file_store_byte:
  strb w0, [x19]
  add x19, x19, #1
  b file_next
file_eof:
  mov x0, #1
file_end:
  str x0, [x26, #48]
file_line:
  stp x21, x22, [x26, #136]
  strb wzr, [x19]
  mov x19, x25
file_spaces:
  ldrb w0, [x19]
  cbz w0, file_resume
  add x19, x19, #1
  cmp w0, #32
  b.eq file_spaces
  cmp w0, #48
  b.cc file_direct
  cmp w0, #58
  b.cs file_direct
file_ascii:
  ldrb w0, [x19]
  cbz w0, submit_row
  add x19, x19, #1
  cmp w0, #32
  b.cc file_invalid
  cmp w0, #127
  b.cs file_invalid
  b file_ascii
submit_row:
  ldp x9, x11, [x26]
  b Lsubmit
file_accepted:
  ldr x0, [x26, #96]
  cbnz x0, Lclose
  ldr x0, [x26, #56]
  cbnz x0, Lclose
file_resume:
  ldr x0, [x26, #48]
  cbz x0, file_row
  ldr x1, [x26, #392]
  cbnz x1, loaded_text
  str x0, [x26, #56]
  mov w0, #82
  strb w0, [x25]
  mov w0, #85
  strb w0, [x25, #1]
  mov w0, #78
  strb w0, [x25, #2]
  strb wzr, [x25, #3]
  b submit_row
source_read_error:
  ldr x0, [x26, #392]
  cbnz x0, load_io_error
  b io_error
file_overflow:
  ldr x0, [x26, #392]
  cbnz x0, load_overflow
  adr x2, overflow_message
  b file_error
file_direct:
  ldr x0, [x26, #392]
  cbnz x0, load_direct
  adr x2, direct_message
  b file_error
file_invalid:
  ldr x0, [x26, #392]
  cbnz x0, load_invalid
  adr x2, ascii_message
file_error:
  ldr x0, [x26, #128]
  ldr x1, [x26, #32]
  stp x0, x1, [sp]
  str x2, [sp, #16]
  mov x0, #2
  adr x1, source_message
  bl _dprintf
  mov x19, #1
  b cleanup⸩

def program (banner : List UInt8) (bar : Nat → String) (shortcut : String → String) : Kraken.AArch64.Program :=
  let bytes : Directive := .byteArray ⟨banner.toArray⟩
  main ++ session banner ++ fileInput ++ disk ++ AArch64.Keyboard.Files.parser ++
    promptFiles ++ AArch64.Keyboard.nativeCode ++
    AArch64.Interpreter.nativeTextCode ++ handlers ++ screen ++ pollKey ++ keyboard ++
    messages ++ fileMessages ++ screenData bar ++ keys shortcut ++ ⸨prog|
    Lbanner:
      ❰bytes❱⸩

end GWBasic.AArch64.Native
