module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Keyboard.Files
public import GWBasic.AArch64.Native.Process

@[expose] public section

namespace GWBasic.AArch64.Native

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Copy the parser's half-open range, preserving case. Only the last
path component contributes an extension. No host shell is involved. -/
def fileName : Kraken.AArch64.Program := ⸨prog|
prompt_file:
  cmp w0, #3
  b.eq file_need_name
  cmp w0, #4
  b.eq file_empty_name
  cmp w0, #5
  b.eq file_bad_option
  mov x19, x0
  add x3, x26, #2624
  mov x4, #0
file_copy_name:
  ldrb w5, [x1]
  strb w5, [x3]
  add x3, x3, #1
  add x1, x1, #1
  cmp w5, #46
  b.ne file_separator
  mov x4, #1
  b file_name_more
file_separator:
  cmp w5, #47
  b.ne file_name_more
  mov x4, #0
  cmp x1, x2
  b.eq file_name_done
file_name_more:
  cmp x1, x2
  b.ne file_copy_name
  cbnz x4, file_name_done
  mov w5, #46
  strb w5, [x3]
  mov w5, #66
  strb w5, [x3, #1]
  mov w5, #65
  strb w5, [x3, #2]
  mov w5, #83
  strb w5, [x3, #3]
  add x3, x3, #4
file_name_done:
  strb wzr, [x3]
  bl flush_output
  add x0, x26, #2624
  cmp w19, #1
  b.eq load_text
  b save_text
file_need_name:
  adr x0, file_operand
  b prompt_error
file_empty_name:
  adr x0, file_number
  b prompt_error
file_bad_option:
  adr x0, file_syntax_message
  b prompt_error⸩

/-- Snapshot the workspace before clearing it. The numbered editor
reuses file_row and Lsubmit. Do not execute RUN at end of file. -/
def loadText : Kraken.AArch64.Program := ⸨prog|
load_text:
  mov x1, #0
  bl _open
  cmp w0, #0
  b.lt load_open_error
  str x0, [x26, #120]
  movz x0, #1, lsl #16
  bl _malloc
  cbz x0, file_alloc_error
  str x0, [x26, #2560]
  mov x1, x25
  movz x2, #1, lsl #16
  bl _memcpy
  ldp x9, x11, [x26]
  str x9, [x26, #2568]
  str x11, [x26, #2576]
  ldr x0, [x26, #416]
  str x0, [x26, #2584]
  ldr x0, [x26, #440]
  str x0, [x26, #2592]
  stp xzr, xzr, [x26, #32]
  stp xzr, xzr, [x26, #48]
  stp xzr, xzr, [x26, #136]
  mov x0, #1
  str x0, [x26, #392]
  mov x11, #1024
  stp xzr, x11, [x26]
  bl clearVariables
  b file_row
load_open_error:
  bl ___error
  ldr w0, [x0]
  cmp w0, #2
  b.ne prompt_io_error
  adr x0, file_missing_message
  b prompt_error
file_alloc_error:
  ldr x0, [x26, #120]
  bl _close
  adr x0, file_memory
  b prompt_error
load_invalid:
  adr x19, file_mode
  b restore_program
load_overflow:
  adr x19, file_row_long
  b restore_program
load_direct:
  adr x19, file_direct_message
  b restore_program
load_io_error:
  adr x19, file_io
  b restore_program
load_diagnostic:
  mov x19, #0
restore_program:
  mov x0, x25
  ldr x1, [x26, #2560]
  movz x2, #1, lsl #16
  bl _memcpy
  ldr x9, [x26, #2568]
  ldr x11, [x26, #2576]
  stp x9, x11, [x26]
  ldr x0, [x26, #2584]
  str x0, [x26, #416]
  ldr x0, [x26, #2592]
  str x0, [x26, #440]
  b load_finish
loaded_text:
  mov x19, #0
load_finish:
  ldr x0, [x26, #2560]
  bl _free
  str xzr, [x26, #2560]
  ldr x0, [x26, #120]
  bl _close
  cbz x19, file_prompt
  mov x0, x19
  b prompt_error⸩

/-- Direct the quoted LIST routine to a temporary file beside the
target, then atomically replace the target after a successful close. -/
def saveText : Kraken.AArch64.Program := ⸨prog|
save_text:
  mov x1, x0
  add x0, x26, #2896
  bl _strcpy
  adr x1, temp_suffix
  bl _strcat
  bl _mkstemp
  cmp w0, #0
  b.lt prompt_io_error
  str x0, [x26, #120]
  mov x0, #2
  str x0, [x26, #392]
  str xzr, [x26, #2600]
  str xzr, [x26, #2608]
  mov x0, x25
  adr x1, file_list
  bl _strcpy
  b submit_row
save_byte:
  cmp w0, #13
  b.eq append_byte
  cmp w0, #10
  b.ne save_count
  str xzr, [x26, #2600]
  b append_byte
save_count:
  ldr x27, [x26, #2600]
  add x27, x27, #1
  str x27, [x26, #2600]
  cmp x27, #255
  b.ls append_byte
  mov x27, #1
  str x27, [x26, #2608]
  b put_done
saved_text:
  bl flush_output
  ldr x0, [x26, #120]
  bl _close
  cbnz w0, save_failed
  ldr x0, [x26, #2608]
  cbnz x0, save_failed
  add x0, x26, #2896
  add x1, x26, #2624
  bl _rename
  cbz w0, file_prompt
save_failed:
  add x0, x26, #2896
  bl _unlink
  ldr x0, [x26, #2608]
  cmp x0, #1
  b.ne prompt_io_error
  adr x0, file_row_long
  b prompt_error
prompt_io_error:
  adr x0, file_io
prompt_error:
  mov x1, x0
  mov x0, #1
  bl _dprintf
file_prompt:
  str xzr, [x26, #120]
  str xzr, [x26, #392]
  mov x21, x25
  add x22, x21, #255
  b prompt⸩

def promptFiles := fileName ++ loadText ++ saveText

def fileMessages : Kraken.AArch64.Program :=
  cstring "file_operand" "Missing operand\r\n" ++
  cstring "file_number" "Bad file number\r\n" ++
  cstring "file_syntax_message" "Syntax error\r\n" ++
  cstring "file_missing_message" "File not found\r\n" ++
  cstring "file_memory" "Out of memory\r\n" ++
  cstring "file_mode" "Bad file mode\r\n" ++
  cstring "file_io" "Disk I/O error\r\n" ++
  cstring "file_row_long" "Line buffer overflow\r\n" ++
  cstring "file_direct_message" "Direct statement in file\r\n" ++
  cstring "file_list" "LIST" ++ cstring "temp_suffix" ".XXXXXX"

end GWBasic.AArch64.Native
