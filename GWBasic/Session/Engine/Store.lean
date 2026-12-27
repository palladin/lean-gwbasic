import GWBasic.Session.Engine.Scanner

/-! Sorted packed program storage, with one little-endian 16-bit line
number, token bytes and a zero terminator per record. LIMIT is one past
the last record. On edits move the suffix in the overlap-safe direction. -/

namespace GWBasic.Session.Engine.Build

def readHeader : Code := do
  load .number .ptr
  addN .tmp .ptr 1
  load .tmp .tmp
  mulN .tmp .tmp 256
  add .number .number .tmp

def nextRecord (r : Var) : Code := do
  let loop ← fresh
  addN r r 2
  mark loop
  load .tmp r
  inc r
  testN .ne .tmp 0 loop

/-- Seek the first line at or above FIRST, leaving its number in NUMBER.
65535 is an end sentinel outside the range of GW-BASIC line numbers. -/
def seek : Code := do
  let top ← fresh
  let done ← fresh
  mov .ptr programBase
  mark top
  mov .number 65535
  test .ge .ptr .limit done
  readHeader
  test .ge .number .first done
  nextRecord .ptr
  jump top
  mark done

private def shiftSuffix : Code := do
  -- [SRC, LIMIT) moves to [FINISH, LAST).
  sub .last .limit .src
  add .last .last .finish
  testN .ge .last (programBase + programCapacity + 1) "memoryError"
  test .eq .src .finish "writeRecord"
  test .lt .src .finish "shiftRight"
  repeatWhile .lt .src .limit do
    load .tmp .src
    store .tmp .finish
    inc .src
    inc .finish
  jump "writeRecord"
  mark "shiftRight"
  copy .aux .last
  repeatWhile .lt .src .limit do
    dec .limit
    dec .aux
    load .tmp .limit
    store .tmp .aux

def editProgram : Code := do
  mark "edit"
  -- DST points to the terminator. Add two header bytes and one NUL.
  subN .size .dst (tokenBase - 3)
  whenN .eq .ch 0 do mov .size 0
  seek
  copy .src .ptr
  test .ne .first .number "insert"
  nextRecord .src
  jump "resize"
  mark "insert"
  testN .eq .size 0 "undefinedLine"
  mark "resize"
  add .finish .ptr .size
  shiftSuffix
  mark "writeRecord"
  copy .limit .last
  copy .current .first
  testN .eq .size 0 "edited"
  store .first .ptr
  inc .ptr
  mov .imm 256
  divide .tmp .first .imm
  store .tmp .ptr
  inc .ptr
  mov .src tokenBase
  inc .dst
  repeatWhile .lt .src .dst do
    load .tmp .src
    store .tmp .ptr
    inc .src
    inc .ptr
  mark "edited"
  call "clearVariables"
  jump "accept"

def lineEnd (label : String) : Code := do
  testN .eq .ch 0 label
  testN .eq .ch 39 label

def statementEnd (label : String) : Code := do
  lineEnd label
  testN .eq .ch 58 label

def requireEnd : Code := do
  let ok ← fresh
  statementEnd ok
  jump "syntax"
  mark ok

private def rangeNumber : Code := do
  let dot ← fresh
  let done ← fresh
  testN .eq .ch 46 dot
  readLineNumber
  jump done
  mark dot
  copy .value .current
  advance
  mark done

private def parseRange : Code := do
  advance
  mov .first 0
  mov .last 65529
  statementEnd "listBegin"
  testN .eq .ch 45 "listRange"
  rangeNumber
  copy .first .value
  testN .eq .ch 45 "listRange"
  copy .last .first
  jump "listBegin"
  mark "listRange"
  advance
  statementEnd "listBegin"
  rangeNumber
  copy .last .value

/-- Expand tokens when listing. A name or number next to a question mark
must remain a separate token when the expanded line is edited again. -/
private def listToken : Code := do
  whenN .eq .ch hexMarker do text "&H"; jump "listBody"
  whenN .eq .ch octalMarker do text "&O"; jump "listBody"
  for kw in keywords do
    whenN .eq .ch kw.token do
      text kw.word
      jump "afterToken"
  put .ch
  jump "listBody"
  mark "afterToken"
  load .ch .cursor
  isDigit .ch "listSpace"
  testN .ge .ch 128 "listSpace"
  whenN .ge .ch 65 do testN .lt .ch 91 "listSpace"
  testN .eq .ch hexMarker "listSpace"
  testN .eq .ch octalMarker "listSpace"
  testN .ne .ch 46 "listBody"
  mark "listSpace"
  putN 32
  jump "listBody"

def listProgram : Code := do
  -- EDIT and syntax-error correction use exactly the same spelling as LIST.
  mark "editCmd"
  advance
  statementEnd "undefinedLine"
  whenN .ne .ch 46 do notDigit .ch "illegal"
  rangeNumber
  requireEnd
  copy .first .value
  mark "editLine"
  copy .current .first
  call "startLine"
  seek
  test .ne .first .number "undefinedLine"
  copy .last .first
  mov .flag Mode.editing
  signal .edit
  jump "listNext"
  mark "list"
  parseRange
  mark "listBegin"
  requireEnd
  seek
  mark "listNext"
  test .ge .ptr .limit "ok"
  test .lt .last .number "ok"
  whenN .ne .flag Mode.editing do signal .tick
  copy .current .number
  copy .acc .number
  call "unsigned"
  putN 32
  addN .cursor .ptr 2
  mark "listBody"
  load .ch .cursor
  inc .cursor
  testN .eq .ch 0 "listEol"
  listToken
  mark "listEol"
  testN .eq .flag Mode.editing "accept"
  call "newline"
  copy .ptr .cursor
  test .ge .ptr .limit "ok"
  readHeader
  jump "listNext"

def newProgram : Code := do
  mark "new"
  advance
  requireEnd
  mov .limit programBase
  mov .current 0
  call "clearVariables"
  jump "ok"

end GWBasic.Session.Engine.Build
