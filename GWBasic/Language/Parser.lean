import GWBasic.Language.Syntax

/-! A text reader for the one-statement-per-line subset. -/

namespace GWBasic

private def parseVariable? (token : String) : Option Variable := do
  let [c] := token.toList | none
  let n := c.toUpper.toNat
  guard ('A'.toNat ≤ n)
  let i := n - 'A'.toNat
  if h : i < 26 then some ⟨i, h⟩ else none

private def parseExpr (op token : String) : Except String Expr := do
  if let some v := parseVariable? token then return .variable v
  let number := if token.startsWith "+" then (token.drop 1).toNat?.map Int.ofNat else token.toInt?
  let some value := number | throw s!"{op} expects an integer literal or a variable A-Z"
  return .literal value

private def parseStatement (tokens : List String) : Except String Statement := do
  let op :: args := tokens | throw "Expected LET, PRINT, GOTO, or END"
  match op.toUpper with
  | "LET" =>
    let [lhs, "=", rhs] := args | throw "LET expects a variable, =, and an expression"
    let some dest := parseVariable? lhs | throw "LET expects a variable A-Z on the left"
    return .assign dest (← parseExpr "LET" rhs)
  | "PRINT" =>
    let [arg] := args | throw "PRINT expects one integer literal or variable"
    return .print (← parseExpr "PRINT" arg)
  | "GOTO" =>
    let [arg] := args | throw "GOTO expects one line number"
    let some target := arg.toNat? | throw "GOTO expects a line number"
    return .goto target
  | "END" =>
    let [] := args | throw "END takes no arguments"
    return .endProgram
  | _ => throw s!"Unknown statement '{op}'"

/-- Read numbered lines in source order so the last edit to a line wins. -/
def parseListing (source : String) : Except String Listing := do
  let mut lines := []
  for (raw, row) in (source.splitOn "\n").zipIdx 1 do
    let tokens := ((raw.replace "=" " = ").splitToList Char.isWhitespace).filter (· != "")
    let label :: rest := tokens | continue
    let some line := label.toNat?
      | throw s!"Source line {row} needs a nonnegative BASIC line number"
    match parseStatement rest with
    | .ok stmt => lines := (line, stmt) :: lines
    | .error msg => throw s!"Source line {row} (BASIC {line}): {msg}"
  return Listing.ofList lines.reverse

end GWBasic
