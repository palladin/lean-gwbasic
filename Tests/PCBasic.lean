/-! Reference results from PC-BASIC 2.0.8 in GW-BASIC mode. The executable
subset compares display bytes and diagnostics. See docs/GW-BASIC.md for
the original output formatting and examples beyond this subset. -/

namespace GWBasic.Tests.PCBasic

structure Case where
  source : String
  stdout : String
  diagnostic : Option String

private def program (source : String) (output : List Int)
    (diagnostic : Option String := none) : Case :=
  ⟨source, String.join (output.map fun n => s!"{n}\n"), diagnostic⟩

/-- File mode retains padding on fractional, scientific and multi-item rows. -/
private def numeric : List Case := [
  ⟨"10 A=16777217\n20 PRINT A\n30 PRINT CDBL(A)", " 1.677722E+07 \n16777216\n", none⟩,
  ⟨"10 A=1.5:PRINT A", " 1.5 \n", none⟩,
  ⟨"10 A#=.1#:A!=A#:A%=1.5:?A%;A;A#;CDBL(A)", " 2  .1  .1  .1000000014901161 \n", none⟩,
  ⟨"10 ?CDBL(CSNG(16777219#));CDBL(16777219!)", " 16777220  16777218 \n", none⟩,
  ⟨"10 ?1E-7;1E-8;1D+16", " .0000001  1E-08  1D+16 \n", none⟩,
  ⟨"10 ?1E-39;1E-38;1D-38", " 0  1E-38  1D-38 \n", none⟩,
  ⟨"10 ?CDBL(1.234567890123456789)", " 1.234567890123457 \n", none⟩,
  ⟨"10 ?1.5%;&HDEAD", " 1.5 -8531 \n", none⟩,
  program "10 Z%=32767.4:?Z%" [32767],
  program "10 A%=-32768.4:?A%" [-32768],
  program "10 ?CINT(.5):?CINT(-2.5)" [1, -3],
  program "10 A%=32767.5" [] (some "Overflow in 10"),
  program "10 A%=-32768.5" [] (some "Overflow in 10"),
  program "10 ?1:?CINT(32768)" [1] (some "Overflow in 10"),
  program "10 Z#=16777217:Y#=Z#:?Y#" [16777217],
  program "10 A!=32768:?A" [32768]
]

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
  numeric ++ listings ++ [
    program "10 IF 0 THEN PRINT 9:PRINT 8 ELSE PRINT 42" [42],
    program "10 FOR I%=1 TO 5:IF I% MOD 2=1 THEN GOSUB 100\n20 NEXT I%:END\n100 PRINT I%:RETURN" [1,3,5],
    program "10 GOSUB 100:PRINT 2\n20 END\n30 PRINT 42:END\n100 RETURN 30" [42],
    program "10 FOR I%=3 TO 1 STEP -1:PRINT I%:NEXT I%" [3,2,1],
    program "10 FOR I=1 TO 3:PRINT I" [] (some "FOR without NEXT in 10"),
    program "10 FOR I=1 TO 2\n20 NEXT J" [] (some "NEXT without FOR in 20"),
    program "10 NEXT" [] (some "NEXT without FOR in 10"),
    program "10 RETURN" [] (some "RETURN without GOSUB in 10"),
    program "10 PRINT &H8000\\-1" [] (some "Overflow in 10"),
    ⟨"10 PRINT 1#/3;5\\2;-5 MOD 2", " .3333333333333333  2 -1 \n", none⟩,
    ⟨"10 PRINT 1/0:PRINT 7", "Division by zero\n 1.701412E+38 \n7\n", none⟩,
    ⟨include_str "../examples/addition.bas", " 42  5  32768 \n 9  3.75  1 \n", none⟩,
    ⟨include_str "../examples/multiplication.bas", " 14  20  280 \n 9  65534 \n", none⟩,
    program "10 PRINT 1+2*3*4:PRINT -2*-3+4" [25, 10],
    program "10 PRINT CINT(200*200)" [] (some "Overflow in 10"),
    program "10 PRINT 1+2*" [] (some "Missing operand in 10"),
    program "10 A%=32767+1-1:PRINT A%" [32767],
    program "10 A=16777216:PRINT A+1-A\n20 A#=16777216:PRINT A#+1-A#" [0, 1],
    program "10 ?1+2-" [] (some "Missing operand in 10"),
    program "10 ?CINT(32767+1)" [] (some "Overflow in 10")
  ] ++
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

#guard cases.length == 144

end GWBasic.Tests.PCBasic
