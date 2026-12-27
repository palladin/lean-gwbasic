module

import Kraken.AArch64.Parser
public import Kraken.AArch64.Semantics

@[expose] public section

namespace GWBasic.Session.AArch64

open Kraken.AArch64 Kraken.AArch64.Parser

/-- X19 is the end of the current text, X20 the next byte to read.
Startup scans the banner, then the editor uses the buffer at 0x600.
X0 carries one code and X30 holds the return address of each BL. -/
def code : Kraken.AArch64.Program := ⸨prog|
startup:
  bl clear_screen
banner_loop:
  bl next_char
  cmp x0, #256
  b.eq prompt
  bl put_byte
  b banner_loop
prompt:
  mov x19, #0x600
  mov x0, #79
  bl put_byte
  mov x0, #107
  bl put_byte
  mov x0, #13
  bl put_byte
  mov x0, #10
  bl put_byte
editing:
  bl read_key
  cmp x0, #256
  b.eq closed
  cmp x0, #13
  b.eq enter_line
  cmp x0, #8
  b.eq backspace
  cmp x19, #0x6ff
  b.eq full
  strb w0, [x19]
  add x19, x19, #1
  bl put_byte
  b editing
full:
  mov x0, #7
  bl put_byte
  b editing
backspace:
  cmp x19, #0x600
  b.eq editing
  sub x19, x19, #1
  bl put_byte
  mov x0, #32
  bl put_byte
  mov x0, #8
  bl put_byte
  b editing
enter_line:
  bl put_byte
  mov x0, #10
  bl put_byte
  b ready
read_key:
  ret
put_byte:
  ret
closed:
  nop
ready:
  mov x20, #0x600
leading:
  bl next_char
  cmp x0, #32
  b.eq leading
  orr x0, x0, #32
  cmp x0, #99
  b.ne prompt
  bl next_char
  orr x0, x0, #32
  cmp x0, #108
  b.ne prompt
  bl next_char
  orr x0, x0, #32
  cmp x0, #115
  b.ne prompt
  bl next_char
  cmp x0, #256
  b.eq clear
  cmp x0, #32
  b.ne prompt
mode:
  bl next_char
  cmp x0, #32
  b.eq mode
  cmp x0, #256
  b.eq clear
  cmp x0, #48
  b.eq trailing
  cmp x0, #49
  b.eq prompt
  cmp x0, #50
  b.ne prompt
trailing:
  bl next_char
  cmp x0, #32
  b.eq trailing
  cmp x0, #256
  b.ne prompt
clear:
  bl clear_screen
  b prompt
next_char:
  cmp x20, x19
  b.eq at_end
  ldrb w0, [x20]
  add x20, x20, #1
char_done:
  ret
at_end:
  mov x0, #256
  b char_done
clear_screen:
  ret⸩

set_option maxRecDepth 4096

@[instance_reducible] def layout : Kraken.WellFormedLayout code where
  start := 0x3e8
  instrSize _ := 4
  instrSize_pos _ := by decide
  alignSize _ := 0
  no_overflow := by decide
  unique_labels := by decide

def executable : Executable := layout.toLayout.apply code

inductive PC where
  | startup | ready | editing | readKey | putByte | clearScreen | closed | internal
  deriving Repr, DecidableEq

def PC.decode (addr : Int64) : PC :=
  let labels : List (Int64 × PC) := [
    (executable.labels.label! "startup", .startup),
    (executable.labels.label! "ready", .ready),
    (executable.labels.label! "editing", .editing),
    (executable.labels.label! "read_key", .readKey),
    (executable.labels.label! "put_byte", .putByte),
    (executable.labels.label! "clear_screen", .clearScreen),
    (executable.labels.label! "closed", .closed)]
  (labels.lookup addr).getD .internal

theorem decode_eq (addr : Int64) :
    PC.decode addr =
      ([(0x3e8, PC.startup), (0x4a4, .ready), (0x424, .editing), (0x498, .readKey),
        (0x49c, .putByte), (0x558, .clearScreen),
        (0x4a0, .closed)].lookup addr).getD .internal := by
  unfold PC.decode Kraken.Labels.label! Kraken.Executable.labels
  rw [Kraken.Executable.withAddresses_eq_mapIdx]
  rfl

end GWBasic.Session.AArch64
