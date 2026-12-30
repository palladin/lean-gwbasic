module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Native.Process

@[expose] public section

namespace GWBasic.AArch64.Native

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Darwin arm64 termios has four 64-bit flag words, c_cc[20] and
two speeds. Preserve ISIG for Ctrl-C. Set VMIN=1, VTIME=0. -/
def terminal : Kraken.AArch64.Program := ⸨prog|
setup_terminal:
  sub sp, sp, #32
  stp x29, x30, [sp, #16]
  add x29, sp, #16
  mov x0, #0
  bl _isatty
  cbz w0, terminal_ok
  mov x0, #0
  add x1, x26, #208
  bl _tcgetattr
  cbnz w0, terminal_done
  add x0, x26, #280
  add x1, x26, #208
  mov x2, #72
  bl _memcpy
  ldp x0, x1, [x26, #280]
  movz x2, #0x300
  bic x0, x0, x2
  ldr x2, [x26, #16]
  cbnz x2, keep_newlines
  mov x2, #2
  bic x1, x1, x2
keep_newlines:
  stp x0, x1, [x26, #280]
  ldr x0, [x26, #304]
  movz x1, #0x108
  bic x0, x0, x1
  str x0, [x26, #304]
  mov x0, #1
  strh w0, [x26, #328]
  adr x0, on_break
  stp x0, xzr, [sp]
  mov x0, #2
  mov x1, sp
  mov x2, #0
  bl _sigaction
  cbnz w0, terminal_done
  mov x0, #0
  mov x1, #0
  add x2, x26, #280
  bl _tcsetattr
  cbnz w0, terminal_done
  mov x0, #1
  str x0, [x26, #152]
  ldr x0, [x26, #16]
  cbnz x0, terminal_ok
  ldr x0, [x26, #168]
  cbz x0, terminal_ok
  str x0, [x26, #160]
  adr x1, screen_enter
  bl _dprintf
terminal_ok:
  mov x0, #0
terminal_done:
  ldp x29, x30, [sp, #16]
  add sp, sp, #32
  ret
restore_terminal:
  ldr x0, [x26, #152]
  cbz x0, terminal_return
  sub sp, sp, #16
  stp x29, x30, [sp]
  mov x29, sp
  ldr x0, [x26, #160]
  cbnz x0, leave_interactive
  ldr x0, [x26, #168]
  cbz x0, restore_mode
  adr x1, reset_text
  b leave_display
leave_interactive:
  adr x1, screen_leave
leave_display:
  bl _dprintf
restore_mode:
  mov x0, #0
  mov x1, #0
  add x2, x26, #208
  bl _tcsetattr
  ldp x29, x30, [sp]
  add sp, sp, #16
terminal_return:
  ret⸩

/-- TIOCGWINSZ returns rows and columns. Darwin passes variadic arguments
on the stack. Write only complete eight-column key captions. -/
def clear : Kraken.AArch64.Program := ⸨prog|
_clear_screen:
  sub sp, sp, #48
  stp x29, x30, [sp, #32]
  add x29, sp, #32
  bl flush_output
  ldr x0, [x26, #168]
  cbnz x0, clear_display
  mov x0, #1
  adr x1, form_feed
  b emit_clear
clear_display:
  ldr x0, [x26, #160]
  cbz x0, plain_clear
  add x0, x26, #384
  str x0, [sp]
  mov x0, #1
  movz x1, #0x7468
  movk x1, #0x4008, lsl #16
  bl _ioctl
  cbnz w0, plain_clear
  ldrh w1, [x26, #384]
  cmp w1, #5
  b.cc plain_clear
  ldrh w2, [x26, #386]
  cmp w2, #8
  b.cc plain_clear
  cmp w2, #32
  b.cc fit_bar
  mov w2, #32
fit_bar:
  mov x3, #8
  udiv x2, x2, x3
  adr x3, caption_lengths
  ldrb w2, [x3, x2]
  adr x3, captions
  sub x0, x1, #1
  stp x0, x1, [sp]
  stp x2, x3, [sp, #16]
  mov x0, #1
  adr x1, clear_bar
  b emit_clear
plain_clear:
  mov x0, #1
  adr x1, clear_text
emit_clear:
  bl _dprintf
  ldp x29, x30, [sp, #32]
  add sp, sp, #48
  ret⸩

def screen := terminal ++ clear

def screenData (bar : Nat → String) : Kraken.AArch64.Program :=
  let lengths : Directive := .byteArray ⟨(List.range 5).toArray.map fun i =>
    (bar (8 * i)).utf8ByteSize.toUInt8⟩
  let erase := "\x1b[?25l\x1b[0;37;40m\x1b[2J\x1b[H"
  cstring "reset_text" "\x1b[0m\x1b[r\x1b[?25h" ++
  cstring "screen_enter" "\x1b[?1049h\x1b[3 q" ++
  cstring "screen_leave" "\x1b[0m\x1b[r\x1b[0 q\x1b[?25h\x1b[?1049l" ++
  cstring "clear_text" (erase ++ "\x1b[?25h") ++
  cstring "clear_bar" (erase ++ "\x1b[1;%dr\x1b[%d;1H%.*s\x1b[H\x1b[?25h") ++
  cstring "form_feed" "\x0c" ++
  cstring "captions" (bar 32) ++ ⸨prog| caption_lengths: ❰lengths❱⸩

end GWBasic.AArch64.Native
