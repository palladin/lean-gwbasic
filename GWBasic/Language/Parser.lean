import GWBasic.Language.Syntax

/-! A text reader for the one-statement-per-line subset. -/

namespace GWBasic

private def parseStatement (tokens : List String) : Except String Statement := do
  let op :: args := tokens | throw "Expected PRINT, GOTO, or END"
  match op.toUpper with
  | "PRINT" =>
    let [arg] := args | throw "PRINT expects one integer literal"
    let value? := if arg.startsWith "+" then (arg.drop 1).toNat?.map Int.ofNat else arg.toInt?
    let some value := value? | throw "PRINT expects an integer literal"
    return .print value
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
    let tokens := (raw.splitToList Char.isWhitespace).filter (· != "")
    let label :: rest := tokens | continue
    let some line := label.toNat?
      | throw s!"Source line {row} needs a nonnegative BASIC line number"
    match parseStatement rest with
    | .ok stmt => lines := (line, stmt) :: lines
    | .error msg => throw s!"Source line {row} (BASIC {line}): {msg}"
  return Listing.ofList lines.reverse

end GWBasic
