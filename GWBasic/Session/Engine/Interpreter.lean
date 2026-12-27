import GWBasic.Session.Engine.Print
import GWBasic.Session.Engine.Safety

/-! Interpreter control. One statement dispatcher serves immediate commands
and stored code. RUN changes the source cursor, never the instruction image.
Only reached statements can signal a BASIC error. -/

namespace GWBasic.Session.Engine.Build

private def dispatch : Code := do
  mark "statement"
  lineEnd "endLine"
  testN .eq .ch 58 "afterStatement"
  for kw in keywords do
    testN .eq .ch kw.token kw.entry
  testN .lt .ch 65 "syntax"
  testN .lt .ch 91 "assign"
  jump "syntax"

  mark "afterStatement"
  lineEnd "endLine"
  testN .ne .ch 58 "syntax"
  advance
  lineEnd "endLine"
  signal .tick
  jump "statement"

  mark "endLine"
  testN .eq .flag Mode.direct "ok"
  -- The cursor may point to a comment, so scan through its terminator.
  mark "skipTail"
  load .ch .cursor
  inc .cursor
  testN .ne .ch 0 "skipTail"
  copy .ptr .cursor
  jump "beginLine"

  mark "beginLine"
  test .ge .ptr .limit "ok"
  readHeader
  copy .line .number
  mov .flag Mode.stored
  addN .cursor .ptr 2
  peek
  signal .tick
  jump "statement"

private def control : Code := do
  mark "run"
  advance
  -- An invalid argument leaves variables intact. Once a line number is
  -- read, RUN (like GOTO) ignores the rest of the line.
  statementEnd "runAll"
  testN .eq .ch 34 "fileError"
  testN .eq .ch 46 "syntax"
  isDigit .ch "runFrom"
  call "atom"
  jump "typeMismatch"
  mark "runFrom"
  readLineNumber
  call "clearVariables"
  jump "seekLine"
  mark "runAll"
  call "clearVariables"
  mov .ptr programBase
  jump "beginLine"

  mark "goto"
  advance
  readLineNumber
  mark "seekLine"
  copy .first .value
  seek
  test .ne .first .number "undefinedLine"
  jump "beginLine"

  mark "cls"
  advance
  statementEnd "clearText"
  call "atom"
  requireEnd
  testN .ne .sign 0 "illegal"
  testN .ge .value 3 "illegal"
  test .ne .start .finish "illegal"
  testN .eq .value 1 "afterStatement"
  mark "clearText"
  signal .clear
  mov .column 0
  jump "afterStatement"

  mark "data"
  inc .cursor
  load .ch .cursor
  testN .eq .ch 0 "endLine"
  testN .eq .ch 58 "afterStatement"
  testN .ne .ch 34 "data"
  mark "dataString"
  inc .cursor
  load .ch .cursor
  testN .eq .ch 0 "endLine"
  testN .ne .ch 34 "dataString"
  jump "data"

  mark "end"
  advance
  requireEnd
  jump "ok"
  mark "stop"
  advance
  requireEnd
  jump "break"
  mark "system"
  advance
  requireEnd
  signal .close

private def diagnostics : Code := do
  for (label, message) in [
      ("syntax", "Syntax error"), ("missing", "Missing operand"),
      ("undefinedLine", "Undefined line number"), ("illegal", "Illegal function call"),
      ("typeMismatch", "Type mismatch"), ("memoryError", "Out of memory"),
      ("overflow", "Overflow"), ("break", "Break"), ("fileError", "File not found")] do
    mark label
    call "startLine"
    text message
    if label == "syntax" then
      whenN .eq .flag Mode.stored do mov .flag Mode.correction
    jump "location"
  mark "location"
  whenN .ne .flag Mode.direct do
    text " in "
    copy .acc .line
    call "unsigned"
  call "newline"
  mark "ok"
  call "startLine"
  text "Ok\r\n"
  whenN .eq .flag Mode.correction do
    mov .flag Mode.direct
    copy .first .line
    jump "editLine"
  mark "accept"
  signal .accept

def interpreter : Code := do
  -- Two fixed entry vectors for submitting a line and interrupting RUN.
  jump "submit"
  jump "break"
  mark "submit"
  scanner
  dispatch
  control
  editProgram
  listProgram
  newProgram
  printing
  numbers
  assignments
  diagnostics
  -- Give the last device call a valid return address as well.
  jump "submit"

end GWBasic.Session.Engine.Build

namespace GWBasic.Session.Engine

def checkedProgram : Except String Checked := do
  let code ← Build.build Build.interpreter
  if h : validGraph code then return ⟨code, h⟩
  throw "Invalid interpreter control flow"

-- A malformed interpreter must fail the library build.
#guard checkedProgram.isOk

def interpreter : Checked :=
  match checkedProgram with
  | .ok g => g
  | .error msg => panic! msg

def program : Graph := interpreter.code

end GWBasic.Session.Engine
