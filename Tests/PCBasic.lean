import GWBasic.Language.Tokenizer

/-! Reference results from PC-BASIC 2.0.8 in GW-BASIC mode. The executable
subset compares integer values and diagnostics. See docs/GW-BASIC.md for
the original output formatting and examples beyond this subset. -/

namespace GWBasic.Tests.PCBasic

structure Case where
  source : String
  output : List Int
  diagnostic : Option String

private def program (source : String) (output : List Int)
    (diagnostic : Option String := none) : Case :=
  ⟨source, output, diagnostic⟩

private def listings : List Case := [
  program (include_str "../examples/compound.bas") [42, -7],
  program (include_str "../examples/let.bas") [42, -7],
  program (include_str "../examples/hello.bas") [42],
  program "30 PRINT 3\n10 PRINT 1\n10 PRINT 4\n20 PRINT 2\n20" [4, 3],
  program "10PRINT 5:? 6" [5, 6],
  program "0 PRINT 0\n65529 PRINT 1" [0, 1],
  program "10 ?42 17" [4217],
  program "10 GO TO 20:PRINT 4\n20 PRINT 2" [2],
  program "10 GOTO 65530\n6553 PRINT 7" [7],
  program "10 GO  TO30:END\n30 PRINT 7" [7],
  program "10 GOTO 30\n20 LET A =\n30 PRINT 42" [42],
  program "10 PRINT 1\n20 LET A =\n30 PRINT 42" [1] (some "Missing operand in 20"),
  program "10 ?1: LET A=" [1] (some "Missing operand in 10"),
  program "10 ?1:GOTO 98:PRINT 2\n20 ?7" [1] (some "Undefined line number in 10"),
  program "10 GOTO 98" [] (some "Undefined line number in 10"),
  program "10 ?1:END:LET A=" [1],
  program "10 ::" [],
  program "10 :?1::?2:" [1, 2],
  program "10 REM ?1:?2\n20 DATA \"x:y\":?2" [2],
  program "10 ?3'hello:print 1" [3],
  program "10 ? 1:REm All done:LET A=" [1],
  program "10 DATA ABC,\"X:Y\",42:PRINT 7" [7],
  program "10 GOTO 30\n20 ?4\n30 REM ?1\n40 ?3" [3],
  program "10 GOTO 30\n30 ::\n40 ?3" [3],
  program "10 LET A=+-1:LET B=A:?B" [-1],
  program "10 GOTO 5 0\n50 PRINT 0" [0],
  program "10 GOTO 100\n100 A=42:?A" [42],
  program "10 A%=3\n10 END" [],
  program "10 PRINT (-&H8000):?&17" [32768, 15],
  program "10 PRINT A:LET A=5:?A:B=A:A=4:?B" [0, 5, 5],
  program "10 GOTO 30:LET A=\n30 END" [],
  program "10 PRINT 1:PRINT 2\n20 END\n10 ?3\n20" [3],
  program "10 ? 1:goto 20+1\n20 ? 2" [1, 2]
]

/-- Every failing statement follows a successful print on the same line. -/
private def errors (message : String) (statements : List String) : List Case :=
  statements.map fun stmt => program ("10 ?2:" ++ stmt) [2] (some (message ++ " in 10"))

private def values : List (String × Int) := [
  ("&H2a", 42), ("&H8000", -32768), ("&HFFFF", -1), ("&O177777", -1),
  ("&17", 15), ("&H0", 0), ("-42", -42), ("--1", 1), ("1 2", 12),
  ("10%", 10), ("(17)", 17), ("(-14)", -14), ("+(-4)", -4), ("Z", 0),
  ("0", 0), ("32768", 32768), ("-32768", -32768), ("+A", 0), ("+z", 0)
]

def cases : List Case :=
  listings ++
  errors "Syntax error" [
    "LET 1=2", "LET A B", "LET A==B", "GOTO", "GOTO -1", "END 20",
    "UNKNOWN", "GOTO20", "PRINT (1", "PRINT *", "A=)"] ++
  errors "Missing operand" [
    "LET A=", "PRINT (", "PRINT +", "PRINT -", "PRINT 1+", "A=1-", "A=(1+"] ++
  values.flatMap fun (expr, value) => [
    program s!"10 A={expr}:?a" [value],
    program s!"10 LET z = {expr}:PRINT Z" [value],
    program s!"10 PRINT {expr}" [value]
  ]

#guard cases.length == 108

-- The notes also cover features that only the tokenizer can handle so far.
private def documentedPrograms : List String :=
  let notes := (include_str "../docs/GW-BASIC.md").crlfToLf
  ((notes.splitOn "\n```basic\n").drop 1).filterMap fun block => do
    let source :: _ :: _ := block.splitOn "\n```" | none
    return source

#guard documentedPrograms.length == 42
#guard documentedPrograms.all fun source =>
  match tokenizeListing source with
  | .ok (_ :: _) => true
  | _ => false

end GWBasic.Tests.PCBasic
