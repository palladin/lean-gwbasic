import Reference.Language.Tokenizer

/-! Translate the executable subset of the token stream to statements.
Keep GW-BASIC errors in the listing so skipped statements cannot raise them. -/

namespace GWBasic.Reference

namespace Parser

/-- Unsupported features are reader limitations. A BASIC syntax error belongs
to a specific statement and is reported only when that statement is run. -/
private inductive Issue where
  | invalid (error : StatementError)
  | unsupported (feature : String)

private def scalar (stem : String) (sigil : Option Sigil) : Except Issue Variable := do
  if sigil.isSome then throw (.unsupported "type suffixes")
  let [c] := stem.toList | throw (.unsupported "multi-character variable names")
  if c < 'A' then throw (.invalid .syntaxError)
  let i := c.toNat - 'A'.toNat
  if h : i < 26 then return ⟨i, h⟩
  throw (.invalid .syntaxError)

/-- After one atom an unfinished operator is a BASIC error. A complete
binary expression needs arithmetic semantics beyond the current subset. -/
private def trailingIssue (rest : List Token) : Issue :=
  let binary := match rest with
    | [.symbol c] => "+-*/\\^=<>".contains c
    | [.keyword word] => ["MOD", "AND", "OR", "XOR", "EQV", "IMP"].contains word
    | [.symbol a, .symbol b] => "<>=".contains a && "<>=".contains b && a != b
    | _ => false
  if binary then .invalid .missingOperand
  else .unsupported "compound expressions or output lists"

/-- Signs are separate tokens. This subset can evaluate them on constants. -/
private def atom : List Token → Except Issue (Expr × List Token)
  | [] => .error (.invalid .missingOperand)
  | .symbol '+' :: rest => atom rest
  | .symbol '-' :: rest => do
    let (expr, tail) ← atom rest
    let .literal n := expr | throw (.unsupported "negation of a variable")
    return (.literal (-n), tail)
  | .symbol '(' :: rest => do
    let (expr, tail) ← atom rest
    match tail with
    | .symbol ')' :: after => return (expr, after)
    | [] => throw (.invalid .syntaxError)
    | _ => throw (trailingIssue tail)
  | .name stem sigil :: rest => do return (.variable (← scalar stem sigil), rest)
  | .decimal spelling :: rest => do
    let some n := spelling.toNat? | throw (.unsupported "floating-point literals")
    return (.literal n, rest)
  | .hex n :: rest | .octal n :: rest => .ok (.literal n, rest)
  | .quoted _ :: _ => .error (.unsupported "strings")
  | .keyword word :: _ => .error (.unsupported word)
  | _ => .error (.invalid .syntaxError)

private def expression (tokens : List Token) : Except Issue Expr := do
  let (e, rest) ← atom tokens
  if !rest.isEmpty then throw (trailingIssue rest)
  return e

private def assignment : List Token → Except Issue Statement
  | .name stem sigil :: .symbol '=' :: rhs => do
    return .assign (← scalar stem sigil) (← expression rhs)
  | .name .. :: .symbol '(' :: _ | .name .. :: .symbol '[' :: _ =>
    .error (.unsupported "array assignment")
  | _ => .error (.invalid .syntaxError)

private def statement : List Token → Except Issue Statement
  | [.keyword "END"] => .ok .endProgram
  | .keyword "END" :: _ => .error (.invalid .syntaxError)
  | .keyword "GOTO" :: .target n :: _ => .ok (.goto n)
  | .keyword "GOTO" :: _ => .error (.invalid .syntaxError)
  | .keyword "LET" :: args => assignment args
  | .name stem sigil :: args => assignment (.name stem sigil :: args)
  | [.keyword "PRINT"] => .error (.unsupported "empty PRINT")
  | .keyword "PRINT" :: .symbol '#' :: _ => .error (.unsupported "file output")
  | .keyword "PRINT" :: .symbol ',' :: _ | .keyword "PRINT" :: .symbol ';' :: _ =>
    .error (.unsupported "output lists")
  | .keyword "PRINT" :: args => .print <$> expression args
  | [.comment _] | [.data _] => .ok .skip
  | .keyword word :: _ => .error (.unsupported word)
  | _ => .error (.invalid .syntaxError)

def parseLine (line : SourceLine) : Except String (LineNumber × List Statement) := do
  let mut body := []
  for part in line.tokens.splitOnP (·.token == .symbol ':') do
    let first :: _ := part | continue
    match statement (part.map (·.token)) with
    | .ok stmt => body := stmt :: body
    | .error (.invalid err) => body := .invalid err :: body
    | .error (.unsupported feature) =>
      throw s!"Source line {line.row}, column {first.column} (BASIC {line.number}): Unsupported {feature}"
  -- A line containing only separators is still a valid jump target.
  return (line.number, if body.isEmpty then [.skip] else body.reverse)

end Parser

def parseLines (lines : List SourceLine) : Except String Listing := do
  return Listing.ofLines (← lines.mapM Parser.parseLine)

def parseListing (source : String) : Except String Listing :=
  tokenizeListing source >>= parseLines

end GWBasic.Reference
