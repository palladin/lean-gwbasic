module

import Kraken.AArch64.Parser
public import Kraken.AArch64.Semantics

@[expose] public section

namespace GWBasic.AArch64.Native

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-!
Darwin arm64. X25 points at 64 KiB of BASIC memory. X26 points at a
zeroed device and scratch storage. All offsets are bytes from X26.

  0..15    saved X9, X11 while reading the next line
 16..31    file mode, EDIT length (256 disables capture)
 32..63    source row, CR, EOF and RUN flags
 64..95    SIGINT flag pointer, remaining steps, bounded flag, initial budget
 96..127   diagnostic, integer row, output length, file descriptor
128..151   file name, input cursor, input length
152..207   terminal flags, previous CR, erase count, shortcut, pending key
208..351   original and working Darwin termios
352..391   key, pollfd, escape sequence, winsize
392..399   prompt file operation (0 idle, 1 LOAD, 2 SAVE, 3 diagnostic)
400..511   saved stack, symbols, text mode, keyboard and guest memory state
512..2559  output bytes
2560..2623 LOAD snapshot and saved pointers, SAVE row length and error
2624..3167 destination path and temporary name (272 bytes each)
4096..8191 file input
8192..73727 temporary strings
73728..77823 sparse guest bytes
-/

/-- Quoted data, including the NUL terminator expected by libSystem. -/
def cstring (name value : String) : Kraken.AArch64.Program :=
  let bytes : Directive := .byteArray (value.toUTF8.push 0)
  ⸨prog| ❰name❱: ❰bytes❱⸩

def signalFlag : Kraken.AArch64.Program :=
  let word : Directive := .byteArray ⟨#[0, 0, 0, 0]⟩
  ⸨prog| Lsignal: ❰word❱⸩

/-- Mach-O page relocations for the one word shared with SIGINT. -/
def flagAddress : Kraken.AArch64.Program :=
  let page := "Lsignal@PAGE"
  let off := "Lsignal@PAGEOFF"
  ⸨prog|
    adrp x9, ❰page❱
    add x9, x9, ❰off❱⸩

def main : Kraken.AArch64.Program := ⸨prog|
_main:
  sub sp, sp, #160
  stp x19, x20, [sp, #64]
  stp x21, x22, [sp, #80]
  stp x23, x24, [sp, #96]
  stp x25, x26, [sp, #112]
  stp x27, x28, [sp, #128]
  stp x29, x30, [sp, #144]
  add x29, sp, #144
  mov w19, w0
  mov x20, x1
  mov x0, #35
  mov x1, #4096
  bl _calloc
  cbz x0, alloc_error
  mov x25, x0
  movz x26, #1, lsl #16
  add x26, x25, x26⸩ ++ flagAddress ++ ⸨prog|
  str x9, [x26, #64]
  mov x0, #256
  str x0, [x26, #24]
  mov x0, #1
  bl _isatty
  str x0, [x26, #168]
  cmp w19, #1
  b.eq interactive
  cmp w19, #4
  b.eq parse_limit
  cmp w19, #2
  b.ne usage
  ldr x21, [x20, #8]
  mov x0, x21
  adr x1, help_option
  bl _strcmp
  cbnz w0, open_listing
  adr x0, help_text
  bl _puts
  b success
interactive:
  bl setup_terminal
  cbnz w0, terminal_error
  b _gwbasic
parse_limit:
  ldr x0, [x20, #8]
  adr x1, steps_option
  bl _strcmp
  cbnz w0, usage
  ldp x22, x21, [x20, #16]
  ldrb w0, [x22]
  sub w0, w0, #48
  cmp w0, #10
  b.cs usage
  bl ___error
  mov x23, x0
  str wzr, [x23]
  mov x0, x22
  add x1, sp, #40
  mov x2, #10
  bl _strtoull
  ldr w1, [x23]
  cbnz w1, usage
  ldr x1, [sp, #40]
  ldrb w1, [x1]
  cbnz w1, usage
  str x0, [x26, #72]
  mov x1, #1
  stp x1, x0, [x26, #80]
open_listing:
  str x21, [x26, #128]
  mov x0, #1
  str x0, [x26, #16]
  ldrb w0, [x21]
  cmp w0, #45
  b.ne file_open
  ldrb w0, [x21, #1]
  cbnz w0, usage
  b file_start
file_open:
  mov x0, x21
  mov x1, #0
  bl _open
  cmp w0, #0
  b.lt io_error
  str x0, [x26, #120]
  b file_start

usage:
  mov x0, #2
  adr x1, usage_text
  bl _dprintf
  mov x19, #2
  b cleanup
alloc_error:
  adr x0, allocation
  bl _perror
  mov x19, #1
  b leave_process
terminal_error:
  adr x0, terminal
  b report_error
io_error:
  ldr x0, [x26, #128]
report_error:
  bl _perror
  mov x19, #1
  b cleanup
statement_limit:
  bl flush_output
  ldr x0, [x26, #88]
  str x0, [sp]
  mov x0, #2
  adr x1, limit_message
  bl _dprintf
success:
  mov x19, #0
  b cleanup
Leditor_closed:
Lclose:
  bl flush_output
  ldr x19, [x26, #96]
cleanup:
  ldr x0, [x26, #120]
  cbz x0, restore_screen
  bl _close
restore_screen:
  bl restore_terminal
  mov x0, x25
  bl _free
leave_process:
  mov w0, w19
  ldp x19, x20, [sp, #64]
  ldp x21, x22, [sp, #80]
  ldp x23, x24, [sp, #96]
  ldp x25, x26, [sp, #112]
  ldp x27, x28, [sp, #128]
  ldp x29, x30, [sp, #144]
  add sp, sp, #160
  ret
on_break:⸩ ++ flagAddress ++ ⸨prog|
  mov w0, #1
  str w0, [x9]
  ret⸩

def messages : Kraken.AArch64.Program :=
  let usage := "Usage: gwbasic [--steps N] [FILE|-]\n"
  cstring "usage_text" usage ++
  cstring "help_text" (usage ++
    "No file opens the prompt. SYSTEM exits. Use - for a listing on stdin.\n" ++
    "F1 LIST, F2 RUN, F3 LOAD and F4 SAVE. Prompt files are numbered ASCII text.\n" ++
    "--steps limits statements in a file. The default is unlimited.") ++
  cstring "help_option" "--help" ++ cstring "steps_option" "--steps" ++
  cstring "allocation" "workspace" ++ cstring "terminal" "terminal" ++
  cstring "limit_message" "Reached the statement limit (%llu). Use --steps N to change it.\n" ++
  cstring "source_message" "%s: Source line %zu: %s\n" ++
  cstring "overflow_message" "Line buffer overflow" ++
  cstring "direct_message" "Direct statement in file" ++
  cstring "disk_message" "Truncated or unsupported tokenized BASIC file" ++
  cstring "ascii_message" "Expected ASCII text"

end GWBasic.AArch64.Native
