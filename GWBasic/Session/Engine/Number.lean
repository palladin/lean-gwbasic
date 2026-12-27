import GWBasic.Session.Engine.Store

/-! Literal reader and the existing file interpreter's A..Z integer
variables. Numeric PRINT has a leading sign cell and a trailing space.
General arithmetic and floating point are separate language features. -/

namespace GWBasic.Session.Engine.Build

/-- Each scalar uses one sign byte followed by eight magnitude bytes. -/
private def variableAddress (r : Var) : Code := do
  testN .lt .ch 65 "syntax"
  testN .ge .ch 91 "syntax"
  subN r .ch 65
  mulN r r scalarSize
  addN r r scalarBase

private def readVariable : Code := do
  variableAddress .aux
  load .tmp .aux
  whenN .ne .tmp 0 do
    mov .tmp 1
    sub .sign .tmp .sign
  addN .aux .aux (scalarSize - 1)
  mov .digit (scalarSize - 1)
  mark "readMagnitude"
  load .tmp .aux
  mulN .value .value 256
  add .value .value .tmp
  dec .aux
  dec .digit
  testN .ne .digit 0 "readMagnitude"
  advance
  jump "atomEnd"

def assignments : Code := do
  mark "let"
  advance
  mark "assign"
  variableAddress .saved
  advance
  testN .ne .ch 61 "syntax"
  advance
  call "atom"
  requireEnd
  test .ne .start .finish "typeMismatch"
  store .sign .saved
  mov .digit (scalarSize - 1)
  mark "writeMagnitude"
  inc .saved
  store .value .saved
  mov .imm 256
  divide .value .value .imm
  dec .digit
  testN .ne .digit 0 "writeMagnitude"
  jump "afterStatement"

  mark "clearVariables"
  mov .tmp scalarBase
  mov .aux 0
  mark "zeroScalar"
  store .aux .tmp
  inc .tmp
  testN .lt .tmp scalarEnd "zeroScalar"
  ret

private def basedLiteral : Code := do
  mark "based"
  mov .radix 8
  whenN .eq .ch hexMarker do mov .radix 16
  advance
  mark "basedDigit"
  isDigit .ch "digitValue"
  testN .lt .ch 65 "basedEnd"
  testN .ge .ch 71 "basedEnd"
  subN .digit .ch 55
  jump "accumulate"
  mark "digitValue"
  subN .digit .ch 48
  mark "accumulate"
  test .ge .digit .radix "basedEnd"
  mul .value .value .radix
  add .value .value .digit
  testN .ge .value 65535 "checkOverflow"
  mark "basedMore"
  advance
  jump "basedDigit"
  mark "checkOverflow"
  testN .ne .value 65535 "overflow"
  jump "basedMore"
  mark "basedEnd"
  whenN .ge .value 32768 do
    mov .tmp 65535
    sub .value .tmp .value
    inc .value
    mov .tmp 1
    sub .sign .tmp .sign
  jump "atomEnd"

private def decimalLiteral : Code := do
  mark "integerDigit"
  copy .aux .value
  mulN .value .value 10
  mov .imm 10
  divide .tmp .value .imm
  test .ne .tmp .aux "overflow"
  subN .digit .ch 48
  add .value .value .digit
  test .lt .value .digit "overflow"
  advance
  isDigit .ch "integerDigit"
  whenN .eq .ch 37 do advance
  whenN .eq .ch 33 do advance
  testN .ne .ch 46 "atomEnd"
  mark "fraction"
  inc .cursor
  copy .start .cursor
  mark "fractionDigit"
  load .ch .cursor
  notDigit .ch "fractionEnd"
  inc .cursor
  jump "fractionDigit"
  mark "fractionEnd"
  -- The scanner has already removed trailing fractional zeros.
  copy .finish .cursor
  peek
  jump "atomEnd"

/-- Input is the current non-space byte. Return a magnitude, sign and
an optional slice of fractional digits, leaving CH on the next token. -/
def numbers : Code := do
  mark "atom"
  mov .value 0
  mov .sign 0
  mov .width 0
  mov .start 0
  mov .finish 0
  mark "unary"
  statementEnd "missing"
  whenN .eq .ch 40 do inc .width; advance; jump "unary"
  whenN .eq .ch 43 do advance; jump "unary"
  whenN .eq .ch 45 do
    mov .tmp 1
    sub .sign .tmp .sign
    advance
    jump "unary"
  testN .eq .ch octalMarker "based"
  testN .eq .ch hexMarker "based"
  testN .eq .ch 46 "fraction"
  testN .eq .ch 34 "typeMismatch"
  isDigit .ch "integerDigit"
  readVariable
  decimalLiteral
  basedLiteral
  mark "atomEnd"
  testN .eq .ch 43 "trailingOperator"
  testN .eq .ch 45 "trailingOperator"
  testN .eq .ch 42 "trailingOperator"
  testN .eq .ch 47 "trailingOperator"
  testN .eq .width 0 "normaliseSign"
  testN .ne .ch 41 "syntax"
  dec .width
  advance
  jump "atomEnd"
  mark "normaliseSign"
  whenN .eq .value 0 do
    let nonzero ← fresh
    test .ne .start .finish nonzero
    mov .sign 0
    mark nonzero
  ret
  mark "trailingOperator"
  advance
  statementEnd "missing"
  jump "syntax"

end GWBasic.Session.Engine.Build
