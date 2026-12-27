import GWBasic.Session.Engine.Number

/-! PRINT on the 80-column text screen. The column counts occupied cells.
A value that would straddle the right margin starts on a new row. -/

namespace GWBasic.Session.Engine.Build

private def columns : UInt16 := 80
private def zone : UInt16 := 14

private def crlf : Code := do
  text "\r\n"
  mov .column 0

/-- Reserve WIDTH cells before sending a value. A single long string
wraps on the display without adding CRLF to the byte stream. Column 80
records a full row until the next value or the end of PRINT. -/
private def beginItem : Code := do
  mark "beginItem"
  copy .link .lr
  testN .eq .width 0 "itemReady"
  whenN .eq .column columns do mov .column 0
  whenN .ne .column 0 do
    add .tmp .column .width
    whenN .ge .tmp (columns + 1) do crlf
  add .column .column .width
  mark "wrap"
  testN .lt .column (columns + 1) "itemReady"
  subN .column .column columns
  jump "wrap"
  mark "itemReady"
  ret .link

/-- Count the digits in ACC and find the divisor for its first digit.
Divide before multiplying so that the power of ten fits at UInt64.max. -/
private def unsigned : Code := do
  mark "measure"
  mov .width 1
  mov .divisor 1
  mov .imm 10
  divide .tmp .acc .imm
  mark "power"
  test .lt .tmp .divisor "measured"
  mulN .divisor .divisor 10
  inc .width
  jump "power"
  mark "measured"
  ret

  -- LIST and diagnostics use unsigned. PRINT has already measured its item.
  mark "unsigned"
  copy .link .lr
  call "measure"
  jump "writeDigit"
  mark "digits"
  copy .link .lr
  mark "writeDigit"
  divide .digit .acc .divisor
  mul .tmp .digit .divisor
  sub .acc .acc .tmp
  addN .digit .digit 48
  put .digit
  mov .imm 10
  divide .divisor .divisor .imm
  testN .ne .divisor 0 "writeDigit"
  ret .link

private def putSlice : Code :=
  repeatWhile .lt .start .finish do
    load .out .start
    signal .put
    inc .start

private def printNumber : Code := do
  call "atom"
  copy .acc .value
  call "measure"
  test .eq .start .finish "padding"
  -- A nonzero fraction below one omits its leading zero.
  whenN .eq .value 0 do mov .width 0
  sub .tmp .finish .start
  add .width .width .tmp
  inc .width
  mark "padding"
  addN .width .width 2
  call "beginItem"
  mov .out 32
  whenN .ne .sign 0 do mov .out 45
  signal .put
  testN .ne .value 0 "integerPart"
  test .ne .start .finish "fractionPart"
  mark "integerPart"
  call "digits"
  test .eq .start .finish "numberSpace"
  mark "fractionPart"
  putN 46
  putSlice
  mark "numberSpace"
  putN 32
  jump "itemEnd"

private def printString : Code := do
  mark "printString"
  inc .cursor
  copy .start .cursor
  mark "stringByte"
  load .ch .cursor
  testN .eq .ch 0 "stringEnd"
  testN .eq .ch 34 "stringEnd"
  inc .cursor
  jump "stringByte"
  mark "stringEnd"
  copy .finish .cursor
  sub .width .finish .start
  call "beginItem"
  putSlice
  whenN .eq .ch 34 do advance
  jump "itemEnd"

private def printComma : Code := do
  mark "comma"
  testN .ge .column ((columns / zone - 1) * zone) "zoneNewline"
  mov .imm zone
  divide .aux .column .imm
  inc .aux
  mulN .aux .aux zone
  repeatWhile .lt .column .aux do
    putN 32
    inc .column
  jump "separator"
  mark "zoneNewline"
  call "newline"
  jump "separator"

def printing : Code := do
  mark "startLine"
  testN .ne .column 0 "newline"
  ret
  mark "newline"
  copy .link .lr
  crlf
  ret .link
  unsigned
  beginItem

  mark "print"
  advance
  mark "itemEnd"
  statementEnd "printEol"
  mark "item"
  testN .eq .ch 59 "separator"
  testN .eq .ch 44 "comma"
  testN .eq .ch 34 "printString"
  printNumber
  printString
  printComma
  mark "separator"
  advance
  statementEnd "afterStatement"
  jump "item"
  mark "printEol"
  whenN .eq .column columns do crlf
  call "newline"
  jump "afterStatement"

end GWBasic.Session.Engine.Build
