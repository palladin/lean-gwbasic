/-!
Text sessions captured from PC-BASIC 2.0.8, GW-BASIC preset, 80 columns.
Each exchange is a typed line and the complete lines displayed after
Enter. A successful edit has no response. Preserve all numeric padding.
-/

namespace GWBasic.Tests.Transcripts

structure Exchange where
  line : String
  rows : List String
  prompt : String := ""

def edit (line : String) : Exchange := { line, rows := [] }
def cmd (line : String) (rows : List String := []) : Exchange := { line, rows := rows ++ ["Ok"] }
def answer (prompt line : String) (rows : List String) : Exchange := { line, rows, prompt }

structure Case where
  name : String
  lines : List Exchange

def Case.input (c : Case) := String.join ((c.lines.map (·.line) ++ ["SYSTEM"]).map (· ++ "\r\n"))

def Case.transcript (c : Case) :=
  let rows := ["Ok"] ++ (c.lines.flatMap fun x => (x.prompt ++ x.line) :: x.rows) ++ ["SYSTEM"]
  String.join (rows.map (· ++ "\r\n"))

private def expanded := ["10 A=7", "20 PRINT A;",
  "30 DATA Mixed, \"Hi:X\", ? , 'abc: PRINT\"!\"", "40 PRINT &HFF",
  "50 GOTO 70", "60 PRINT\"skipped\"", "70 PRINT-2"]

private def fill (n : Nat) := String.ofList (List.replicate n 'a')

private def margins : Case := ⟨"right margin and print zones", [
  cmd s!"? \"{fill 79}\";12" [fill 79, " 12 "],
  cmd s!"? \"{fill 79}\";\"abc\"" [fill 79, "abc"],
  cmd s!"? \"{fill 77}\";1" [fill 77 ++ " 1 ", ""],
  cmd s!"? \"{fill 80}\"" [fill 80, ""],
  cmd s!"? \"{fill 80}\";" [fill 80],
  cmd s!"? \"{fill 81}\"" [fill 81],
  cmd s!"? \"{fill 55}\",5" [fill 55 ++ "  5 "],
  cmd s!"? \"{fill 56}\",5" [fill 56, " 5 "]]⟩

private def numericTypes : Case := ⟨"typed assignments and conversion", [
  cmd "A=16777217:A#=16777217:A%=1.5",
  cmd "?A;A!;A#;A%" [" 1.677722E+07  1.677722E+07  16777217  2 "],
  cmd "?CDBL(A);CDBL(A!);CDBL(A#)" [" 16777216  16777216  16777217 "],
  cmd "A!=-1.5:A%=-2.5", cmd "?A;A!;A%;A#" ["-1.5 -1.5 -3  16777217 "],
  cmd "A%=32767.5" ["Overflow"], cmd "?A%" ["-3 "],
  cmd "A%=-32768.4:?A%" ["-32768 "], cmd "A%=-32768.5" ["Overflow"],
  cmd "?A%" ["-32768 "],
  cmd "?CINT(.5);CINT(-.5);CINT(2.5);CINT(-2.5)" [" 1 -1  3 -3 "],
  cmd "?CDBL(.1!);.1#;CSNG(.1#)" [" .1000000014901161  .1  .1 "],
  cmd "?CDBL(CSNG(16777219#));CDBL(16777219!)" [" 16777220  16777218 "],
  cmd "?CINT(32768)" ["Overflow"]]⟩

private def numericDisplay : Case := ⟨"MBF display and limits", [
  cmd "?9999999999999999.50#;9999999999999999.75#" [" 9999999999999999  1000000000000000 "],
  edit "10 ?9999999999999999.75#", cmd "LIST" ["10 PRINT 1000000000000000#"],
  cmd "?1E-7;1E-8;1E+07;1D+16" [" .0000001  1E-08  1E+07  1D+16 "],
  cmd "?1E-39;1E-38;1D-38" [" 0  1E-38  1D-38 "],
  cmd "?1E+39" ["Overflow", " 1.701412E+38 "],
  cmd "?1D+39" ["Overflow", " 1.701411834604692D+38 "],
  cmd "?32768%;1.5%;&HFFFF;&HDEAD;&O177777;&H8000" [" 32768  1.5 -1 -8531 -1 -32768 "],
  cmd "?CDBL(CSNG(1.0000000596046448#))" [" 1 "],
  cmd "?CDBL(CSNG(1.0000001788139343#))" [" 1.00000011920929 "],
  cmd "?CDBL(1.234567890123456789)" [" 1.234567890123457 "],
  cmd "?CDBL(1E-37);CDBL(.001)" [" 9.99999991097579D-38  1.000000047497451D-03 "],
  cmd "?1E-40;1D-40;1D38;1.25E-5" [" 0  0  1D+38  .0000125 "]]⟩

private def numericListing : Case := ⟨"packed numeric tokens and edits", [
  edit "10 LET A=16777217", edit "20 PRINT A", edit "30 PRINT CDBL(A)",
  cmd "LIST" ["10 LET A=16777217#", "20 PRINT A", "30 PRINT CDBL(A)"],
  cmd "RUN" [" 1.677722E+07 ", " 16777216 "],
  edit "10 A#=12345678:A!=.125:A%=2.5", edit "20 ?A#;A;A%",
  edit "30 ?1E+4;3.40#;32768;12345678!;1E-9;1D22",
  cmd "LIST" ["10 A#=12345678#:A!=.125:A%=2.5", "20 PRINT A#;A;A%",
    "30 PRINT 10000!;3.4#;32768!;1.234568E+07;1E-09;1D+22"],
  cmd "RUN" [" 12345678  .125  3 ", " 10000  3.4  32768  1.234568E+07  1E-09  1D+22 "],
  edit "20", cmd "RUN" [" 10000  3.4  32768  1.234568E+07  1E-09  1D+22 "],
  cmd "NEW", cmd "?A;A!;A#;A%" [" 0  0  0  0 "]]⟩

private def numericEdges : Case := ⟨"conversion warnings and scalar boundaries", [
  cmd "?0E1;0E0;0E-1;0.0E1" [" 1.469368E-38  0  0  0 "],
  cmd "?1E2%;1E- 2" [" 100  .01 "],
  cmd "?1;CSNG(-1.7014118D38);2" [" 1 Overflow", "-1.701412E+38  2 "],
  cmd "A=1.7014118D38" ["Overflow"],
  cmd "?A;CDBL(A)" [" 1.701412E+38  1.701411733192644D+38 "],
  cmd "?CINT(CSNG(-1.7014118D38))" ["Overflow", "Overflow"],
  cmd "Z%=32767:Z=-2.5!:Z#=1D20:?Z%;Z!;Z#" [" 32767 -2.5  1D+20 "],
  cmd "?A#;A!;A%" [" 0  1.701412E+38  0 "],
  cmd "CLS 32768" ["Overflow"]]⟩

def cases : List Case := [
  numericTypes, numericDisplay, numericListing, numericEdges,
  ⟨"direct", [
    cmd "PRINT \"HELLO WORLD\"" ["HELLO WORLD"],
    cmd "PRINT 42" [" 42 "],
    cmd "? \"HELLO\"" ["HELLO"],
    cmd "?" [""],
    cmd "? \"a\";\"B\"" ["aB"],
    cmd "? -2;3;\"hi\"" ["-2  3 hi"],
    cmd "PRINT 7,8,9" [" 7             8             9 "],
    cmd "print \"a\";:PRINT \"b\"" ["ab"],
    cmd "PRINT \"open" ["open"],
    cmd "PRINT ;",
    edit "",
    cmd "? 0" [" 0 "]]⟩,
  ⟨"edit and run", [
    edit "30 END", edit "10 ? \"a\";", edit "20 ? -7",
    cmd "RUN" ["a-7 "],
    cmd "LIST" ["10 PRINT \"a\";", "20 PRINT -7", "30 END"],
    edit "20 print \"Longer text\"",
    cmd "LIST 20-" ["20 PRINT \"Longer text\"", "30 END"],
    cmd "RUN 20" ["Longer text"],
    edit "20 ? 9", edit "30",
    cmd "LIST" ["10 PRINT \"a\";", "20 PRINT 9"],
    cmd "RUN" ["a 9 "],
    cmd "NEW", cmd "LIST", cmd "RUN",
    cmd "RUN 10" ["Undefined line number"],
    cmd "100" ["Undefined line number"],
    cmd "PRINT \"still here\"" ["still here"]]⟩,
  ⟨"diagnostics", [
    cmd "BAD" ["Syntax error"], cmd "PRINT 1+" ["Missing operand"],
    cmd "LIST X" ["Syntax error"], cmd "RUN 9" ["Undefined line number"],
    cmd "CLS 3" ["Illegal function call"],
    edit "10 ? \"x\";", edit "20 GOTO 99",
    cmd "RUN" ["x", "Undefined line number in 20"],
    edit "20 STOP", cmd "RUN" ["x", "Break in 20"],
    edit "20 END", cmd "RUN" ["x"], cmd "LIST 20-10"]⟩,
  ⟨"ranges and control", [
    edit "10 ? \"a\":goto 40", edit "30 BAD", edit "20 ? \"skip\"",
    edit "40 REM Mixed:print", edit "50 ?\"done\"",
    cmd "list 10-40" ["10 PRINT \"a\":GOTO 40", "20 PRINT \"skip\"", "30 BAD", "40 REM Mixed:print"],
    cmd "list ." ["40 REM Mixed:print"],
    cmd "list -20" ["10 PRINT \"a\":GOTO 40", "20 PRINT \"skip\""],
    cmd "list 50-" ["50 PRINT\"done\""],
    cmd "run" ["a", "done"], cmd "RUN 50" ["done"], cmd "GOTO 50" ["done"],
    cmd "NEW",
    edit "65529 ? 123", edit "0 ? \"zero\"", edit "10 ? 1",
    cmd "list" ["0 PRINT \"zero\"", "10 PRINT 1", "65529 PRINT 123"],
    cmd "run" ["zero", " 1 ", " 123 "],
    edit "0", cmd "list" ["10 PRINT 1", "65529 PRINT 123"],
    cmd "65530 ? 1" ["Syntax error"], cmd "RUN 0" ["Undefined line number"]]⟩,
  ⟨"numeric output", [
    cmd "A=42", cmd "PRINT A" [" 42 "], edit "20 PRINT A", cmd "RUN" [" 0 "],
    edit "10 let a=&h2a", cmd "LIST" ["10 LET A=&H2A", "20 PRINT A"],
    cmd "RUN" [" 42 "], cmd "PRINT A" [" 42 "],
    edit "20 PRINT -7;", edit "30 ? A", cmd "RUN" ["-7  42 "],
    cmd "NEW", cmd "? A" [" 0 "],
    cmd "? &HFFFF, &O17" ["-1             15 "],
    cmd "? 0.125; -1.005" [" .125 -1.005 "],
    cmd "? 42,0,-12;" [" 42            0            -12 "],
    cmd "PRINT \"a\" \"B\"" ["aB"],
    cmd "? \"colon:and ?\",\"a'b\"" ["colon:and ?   a'b"]]⟩,
  ⟨"keyword expansion and current line", [
    edit "10 a=7", edit "20 ?a;", edit "30 DATA Mixed, \"Hi:X\", ? , 'abc: ?\"!\"",
    edit "40 ?&hff", edit "50 GO TO 70", edit "60 ?\"skipped\"", edit "70 ?-2",
    cmd "LIST" expanded, cmd "RUN" [" 7 !", " 255 ", "-2 "],
    cmd "EDIT 99" ["Undefined line number"], cmd "LIST .", cmd "LIST 10-." expanded,
    cmd "RUN 60" ["skipped", "-2 "], cmd "NEW", cmd "LIST",
    cmd "? 1,2,3,4,5,6" [" 1             2             3             4             5 ", " 6 "],
    cmd "RUN"]⟩,
  ⟨"RUN arguments and numeric listings", [
    edit "10 ?A  ", cmd "A=9", cmd "RUN X" ["Type mismatch"], cmd "?A" [" 9 "],
    cmd "RUN ." ["Syntax error"], cmd "?A" [" 9 "], cmd "RUN +" ["Missing operand"],
    cmd "? \"line \";:LIST 10" ["line 10 PRINT A"],
    cmd "RUN 10+2" [" 0 "], cmd "A=5", cmd "RUN 99" ["Undefined line number"],
    cmd "?A" [" 0 "], edit "20 ? 0.125; -1.005", edit "30 ? 3.40; 3.000",
    edit "40 ?&H000a; &17", cmd "LIST 20-" ["20 PRINT .125; -1.005",
      "30 PRINT 3.4; 3!", "40 PRINT &HA; &O17"],
    cmd "RUN 20" [" .125 -1.005 ", " 3.4  3 ", " 10  15 "],
    cmd "? &8" [" 0  8 "], cmd "? &O9" [" 0  9 "], cmd "NEW"]⟩,
  ⟨"literal boundaries and line references", [
    cmd "?32767%0" [" 32767  0 "], cmd "?&O99999" [" 0  99999 "],
    cmd "RUN CINT(32768)" ["Overflow"], cmd "?CINT(32768)+" ["Overflow"],
    cmd "A=CINT(32768)x" ["Overflow"], cmd "RUN .5" ["Syntax error"],
    edit "10 RUN A 1%23456", edit "20 LIST ? 99999%", edit "30 GOTO 1.50", edit "40 LIST .005",
    cmd "LIST" ["10 RUN A 1%23456", "20 LIST PRINT 99999%", "30 GOTO 1.50", "40 LIST .5"],
    cmd "NEW"]⟩,
  ⟨"arithmetic in stored and direct statements", [
    edit "10 A%=40", edit "20 A%=A%+2", edit "30 PRINT A%;10-3-2;32767+1",
    cmd "LIST" ["10 A%=40","20 A%=A%+2","30 PRINT A%;10-3-2;32767+1"],
    cmd "RUN" [" 42  5  32768 "],
    cmd "?10-(3-2);1.5+2.25;16777217#-16777216!" [" 9  3.75  1 "],
    cmd "?-(-4+1)-2;CINT(1.5+2.25)" [" 1  4 "],
    cmd "?1E38+1E38" ["Overflow"," 1.701412E+38 "],
    cmd "?1+2-" ["Missing operand"], cmd "?&H8000-&H8000" [" 0 "]]⟩,
  ⟨"multiplication and precedence", [
    edit "10 A%=2+3*4", edit "20 B#=(2+3)*4", edit "30 PRINT A%;B#;A%*B#",
    edit "40 PRINT 1.5#*3*2;32767*2",
    cmd "LIST" ["10 A%=2+3*4", "20 B#=(2+3)*4", "30 PRINT A%;B#;A%*B#",
      "40 PRINT 1.5#*3*2;32767*2"],
    cmd "RUN" [" 14  20  280 ", " 9  65534 "],
    cmd "?1+2*3*4;1*2-3*4" [" 25 -10 "],
    cmd "?1D38*2;5" ["Overflow", " 1.701411834604692D+38  5 "],
    cmd "?CINT(200*200)" ["Overflow"], cmd "?1+2*" ["Missing operand"],
    cmd "?1**2" ["Syntax error"], cmd "?1*" ["Missing operand"],
    cmd "?1*2+3*4" [" 14 "], cmd "?CDBL(1.234567!*7.654321!)" [" 9.449772834777832 "]]⟩,
  ⟨"division and comparisons", [
    cmd "?1/3;1#/3;5.5\\2.1;-7 MOD 3" [" .3333334  .3333333333333333  3 -1 "],
    cmd "?1<2; 2>=2; -4>2; -1=1; 0<>1; 2=>2" ["-1 -1  0  0 -1 -1 "],
    cmd "?7+2*3\\2 MOD 2" [" 8 "], cmd "?1/0" ["Division by zero", " 1.701412E+38 "],
    cmd "?&H8000\\-1" ["Overflow"], cmd "?&H8000 MOD -1" [" 0 "],
    cmd "?40000\\2" ["Overflow"], cmd "?1/" ["Missing operand"]]⟩,
  ⟨"loop bounds and matching NEXT", [
    cmd "FOR I%=1 TO 2:FOR J%=1 TO 2:?I%;J%:NEXT J%,I%" [" 1  1 ", " 1  2 ", " 2  1 ", " 2  2 "],
    cmd "FOR I=3 TO 1 STEP -1: ?I:NEXT I" [" 3 ", " 2 ", " 1 "],
    cmd "FOR I%=5 TO 1:?I%:NEXT I%:?I%" [" 6 "],
    cmd "FOR I=1 TO 2 STEP .5:?I:NEXT I" [" 1 ", " 1.5 ", " 2 "],
    cmd "FOR I=1 TO 2:?I" ["FOR without NEXT"],
    cmd "FOR I=1 TO 2:FOR J=1 TO 2:NEXT J ' ,i" ["FOR without NEXT"],
    cmd "FOR I=1 TO 2:FOR J=1 TO 2:NEXT J \"x,i\"" ["FOR without NEXT"],
    cmd "FOR I=1 TO 2:FOR J=1 TO 2:NEXT J REM ,I" ["FOR without NEXT"],
    cmd "NEXT" ["NEXT without FOR"], cmd "RETURN" ["RETURN without GOSUB"],
    cmd "FOR I%=32767 TO 32767:NEXT" ["Overflow"]]⟩,
  ⟨"stack diagnostics and prompt recovery", [
    edit "10 PRINT \"x\";:RETURN", cmd "RUN" ["x", "RETURN without GOSUB in 10"],
    edit "10 FOR I=1 TO 2", cmd "RUN" ["FOR without NEXT in 10"],
    edit "20 NEXT J", cmd "RUN" ["NEXT without FOR in 20"],
    cmd "?7" [" 7 "]]⟩,
  ⟨"nested branches and subroutines", [
    cmd "IF 0 THEN ?0 ELSE ?1:?2" [" 1 ", " 2 "],
    cmd "IF 1 THEN ?1:?2 ELSE ?0" [" 1 ", " 2 "],
    cmd "IF 1 THEN IF 0 THEN ?1 ELSE ?2 ELSE ?3" [" 2 "],
    cmd "IF 0 THEN IF 1 THEN ?1 ELSE ?2 ELSE ?3" [" 3 "],
    edit "10 GOSUB 100:PRINT 9:END", edit "100 GOSUB 200:PRINT 2:RETURN",
    edit "200 PRINT 1:RETURN", cmd "RUN" [" 1 ", " 2 ", " 9 "],
    cmd "GOSUB 200:PRINT 3" [" 1 ", " 3 "],
    cmd "GOSUB 200 \"x:y\":PRINT 4" [" 1 ", " 4 "],
    cmd "GOSUB 200 \"x'y\":PRINT 5" [" 1 ", " 5 "],
    cmd "GOSUB 200 \"unfinished:PRINT 6" [" 1 "],
    cmd "GOSUB 200 REM :PRINT 7" [" 1 "],
    cmd "GOSUB 200 DATA x'y:PRINT 8" [" 1 ", " 8 "], cmd "NEW",
    edit "10 IF 1 THEN 30 ELSE 40", edit "20 PRINT 2", edit "30 PRINT 3:END", edit "40 PRINT 4",
    cmd "RUN" [" 3 "], cmd "NEW"]⟩,
  ⟨"INPUT validates the row and resumes direct mode", [
    edit "INPUT \"Pair\";X%,Y#:?X%;Y#", answer "Pair? " "1" ["?Redo from start"],
    answer "Pair? " "1,2" [" 1  2 ", "Ok"],
    edit "INPUT \"Radius\",R:PRINT R*R", answer "Radius" "3" [" 9 ", "Ok"],
    edit "INPUT X:PRINT X", answer "? " "5+2" ["?Redo from start"], answer "? " "5" [" 5 ", "Ok"],
    edit "INPUT A%,B%,C#", answer "? " "-2.5,,1D30" ["Ok"], cmd "?A%;B%;C#" ["-3  0  1D+30 "],
    edit "INPUT N:PRINT N", answer "? " "&HFF" [" 255 ", "Ok"],
    edit "INPUT A%:PRINT A%", answer "? " "40000" ["Overflow", "Ok"]]⟩,
  ⟨"numeric input and loop conversion boundaries", [
    edit "INPUT X", answer "? " "1.7014118D38" ["Overflow", "Ok"], cmd "?X" [" 1.701412E+38 "],
    edit "INPUT X", answer "? " "&H10000" ["?Redo from start"], answer "? " "6" ["Ok"], cmd "?X" [" 6 "],
    edit "INPUT X", answer "? " "-&H1" ["?Redo from start"], answer "? " "+&H1" ["?Redo from start"],
    answer "? " "&HFFFF" ["Ok"], cmd "?X" ["-1 "],
    edit "INPUT X", answer "? " "1.2.3" ["Ok"], cmd "?X" [" 1.23 "],
    edit "INPUT X", answer "? " "42%" ["?Redo from start"], answer "? " "3" ["Ok"], cmd "?X" [" 3 "],
    cmd "FOR X=1.7014118D38 TO 1 STEP -1: ?X:END:NEXT" ["Overflow", " 1.701412E+38 "]]⟩,
  ⟨"factor listing", [
    edit "10 INPUT \"Number\";N%", edit "20 FOR I%=1 TO N%",
    edit "30 IF N% MOD I%=0 THEN GOSUB 100", edit "40 NEXT I%", edit "50 END",
    edit "100 PRINT I%", edit "110 RETURN", edit "RUN",
    answer "Number? " "28" [" 1 ", " 2 ", " 4 ", " 7 ", " 14 ", " 28 ", "Ok"]]⟩,
  ⟨"reserved words end line-number mode", [
    edit "10 GOTO KEY 0011.250", edit "20 GOTO USING 0011.250", edit "30 GOTO AND 0011.250",
    cmd "LIST" ["10 GOTO KEY 11.25", "20 GOTO USING 11.25", "30 GOTO AND 11.25"]]⟩,
  ⟨"keyword spacing before radix literals and print shorthand", [
    edit "10 KEY&H10", edit "20 COLOR&O10", edit "30 PRINT CHR&H01", edit "40 DEF SEG&H10",
    edit "50 KEY?5", edit "60 SEG?5",
    cmd "LIST" ["10 KEY &H10", "20 COLOR &O10", "30 PRINT CHR&H1", "40 DEF SEG&H10",
      "50 KEY PRINT 5", "60 SEG PRINT 5"]]⟩,
  ⟨"RUN evaluates numeric and string arguments before checking the file", [
    cmd "A=42", cmd "RUN A" ["Type mismatch"], cmd "?A" [" 42 "],
    cmd "RUN A$" ["Bad file number"], cmd "RUN \"\"" ["Bad file number"],
    cmd "RUN \"A\"+1" ["Type mismatch"], cmd "RUN CHR$(65)" ["File not found"],
    cmd "RUN LEN(\"A\")" ["Type mismatch"], cmd "RUN CHR$(-1)" ["Illegal function call"],
    cmd "RUN \"A\"" ["File not found"], cmd "?A" [" 42 "]]⟩,
  ⟨"unary signs on strings", [
    cmd "PRINT +\"A\"" ["A"], cmd "PRINT -\"A\"" ["A"], cmd "PRINT -CHR$(65)" ["A"],
    cmd "PRINT -(\"AB\")" ["AB"], cmd "PRINT --\"A\"" ["A"], cmd "PRINT \"A\"+-\"B\"" ["AB"],
    cmd "S$=\"XY\"", cmd "PRINT -S$" ["XY"], cmd "PRINT -S$=S$" ["-1 "],
    cmd "PRINT -\"A\"^1" ["Type mismatch"], cmd "PRINT -2^2" ["-4 "]]⟩,
  ⟨"screen validation before effects", [
    cmd "LOCATE 0,10" ["Illegal function call"], cmd "LOCATE 1,81" ["Illegal function call"],
    cmd "WIDTH 40X" ["Illegal function call"], cmd "WIDTH 40,2X" ["Syntax error"],
    cmd "COLOR 1,2X" ["Syntax error"], cmd "COLOR 1X" ["Syntax error"],
    cmd "LOCATE 1,2X" ["Syntax error"], cmd "SCREEN 2X" ["Syntax error"], cmd "PRINT 5" [" 5 "]]⟩,
  ⟨"typed command arguments and diagnostic order", [
    cmd "CLS \"abc\"" ["Type mismatch"],
    cmd "CLS 1X" ["Illegal function call"],
    cmd "CLS 1,",
    cmd "CLS 3X" ["Illegal function call"],
    cmd "CLS 1,2" ["Syntax error"],
    cmd "DEF SEG=\"a\",7" ["Type mismatch"],
    cmd "DEF SEG=1,7" ["Syntax error"],
    cmd "POKE \"a\"" ["Type mismatch"],
    cmd "POKE 1/0" ["Division by zero", "Overflow"],
    cmd "POKE 1,\"X\"X" ["Type mismatch"],
    cmd "PRINT USING 1" ["Type mismatch"],
    cmd "PRINT USING 1,2" ["Type mismatch"],
    cmd "PRINT USING 1/0" ["Division by zero", "Type mismatch"],
    cmd "PRINT USING \"\"" ["Illegal function call"],
    cmd "PRINT USING \"###\"" ["Syntax error"],
    cmd "PRINT \"Q\"; USING \"##\";1" ["Q 1"],
    cmd "PRINT USING \"##\";1X" [" 1", "Syntax error"],
    cmd "PRINT USING \"##\";1;;2" [" 1", "Syntax error"],
    cmd "PRINT CINT(\"a\",1)" ["Syntax error"],
    cmd "PRINT CDBL(\"a\",1)" ["Syntax error"],
    cmd "PRINT CSNG(\"a\",1)" ["Syntax error"]]⟩,
  ⟨"string comparisons and non-string operators", [
    cmd "PRINT \"a\"\\\"b\"" ["Type mismatch"], cmd "PRINT \"a\"^\"b\"" ["Type mismatch"],
    cmd "PRINT \"a\"=\"b\"" [" 0 "], cmd "PRINT \"a\">\"b\"" [" 0 "],
    cmd "PRINT \"a\"<>\"b\"" ["-1 "], cmd "PRINT \"a\"=<\"b\"" ["-1 "]]⟩,
  ⟨"default type ranges and reserved words", [
    cmd "A=42", cmd "B=43", cmd "D=12", cmd "E=13", cmd "F=14",
    cmd "DEFDBL A-BX" ["Syntax error"], cmd "?A;B" [" 0  0 "],
    cmd "DEFDBL D,KEY" ["Syntax error"], cmd "?D" [" 0 "],
    cmd "DEFDBL E-LEN" ["Syntax error"], cmd "?E" [" 13 "],
    cmd "DEFDBL FFFFF" ["Syntax error"], cmd "?F" [" 0 "],
    cmd "L=123", cmd "DEFDBL LEN" ["Syntax error"], cmd "?L" [" 123 "]]⟩,
  ⟨"SPC is confined to PRINT items", [
    cmd "?1+SPC(1/0)" ["Syntax error"], cmd "?1+SPC(1)" ["Syntax error"],
    cmd "RUN SPC(INKEY$)" ["Syntax error"], cmd "?SPC(1);42" ["  42 "],
    cmd "PRINT LEN(SPC(300))" ["Syntax error"]]⟩,
  ⟨"VAL numeric blanks", [
    cmd "?VAL(\"1\"+CHR$(9)+\"2\")" [" 12 "],
    cmd "?VAL(\"1\"+CHR$(10)+\"2\")" [" 12 "],
    cmd "?VAL(\"1\"+CHR$(11)+\"2\")" [" 1 "],
    cmd "?VAL(\"1\"+CHR$(12)+\"2\")" [" 1 "],
    cmd "?VAL(\"1\"+CHR$(13)+\"2\")" [" 1 "],
    cmd "?VAL(\"1\"+CHR$(32)+\"2\")" [" 12 "]]⟩,
  ⟨"unary signs group powers", [
    cmd "?2^+3^2" [" 512 "], cmd "?2^-3^2" [" 1.953125E-03 "],
    cmd "?2^3^2" [" 64 "], cmd "?2^+-3^2" [" 1.953125E-03 "],
    cmd "?2^--3^2" [" 512 "], cmd "?2^++3^2" [" 512 "],
    cmd "?2^+3^+2" [" 512 "], cmd "?2^+3*2" [" 16 "]]⟩,
  ⟨"statement keywords cannot call functions", [
    cmd "?TO(1/0)" ["Syntax error"], cmd "?THEN(1/0)" ["Syntax error"],
    cmd "?STEP(1/0)" ["Syntax error"], cmd "?1+TO(1/0)" ["Syntax error"],
    cmd "RUN THEN(1/0)" ["Syntax error"], cmd "?TO(\"a\"+2)" ["Syntax error"]]⟩,
  ⟨"hexadecimal operand boundaries", [
    cmd "?&H1 AND 1" [" 1 "], cmd "?&H1A AND 1" [" 0 "],
    cmd "?&H1 A" [" 1  0 "], cmd "?&H1 DEF" [" 1 ", "Syntax error"],
    cmd "?&H1 OR &H2" [" 3 "], cmd "?&H 4 F" [" 0  4  0 "]]⟩,
  ⟨"STR$ preserves pending double operands", [
    cmd ("?" ++ String.join (List.replicate 45 "1#+(") ++ "VAL(STR$(2))" ++
      String.join (List.replicate 45 ")")) [" 47 "]]⟩,
  ⟨"logical operands are converted from left to right", [
    cmd "?40000 AND \"A\"" ["Overflow"], cmd "?40000 OR \"\"" ["Overflow"],
    cmd "?\"a\" AND 40000" ["Type mismatch"], cmd "?40000 AND 0" ["Overflow"],
    cmd "?1 AND \"B\"" ["Type mismatch"],
    cmd "?-1 AND 7" [" 7 "], cmd "?-32768 OR 3" ["-32765 "],
    cmd "?-1 OR -32768" ["-1 "], cmd "?0 AND -32768" [" 0 "],
    cmd "?32767 OR -32768" ["-1 "], cmd "?7.5 AND 9" [" 8 "],
    cmd "?7.5 OR 2.5" [" 11 "], cmd "?-6 MOD 4" ["-2 "], cmd "?-6\\4" ["-1 "]]⟩,
  ⟨"zero and overflowing power operands", [
    cmd "?0^1E-20" [" 0 "],
    cmd "?0^1E-10" [" 0 "],
    cmd "?0^0!" [" 1 "],
    cmd "?0^-1E-20" ["Division by zero", " 1.701412E+38 "],
    cmd "?1.70141183D38^0" ["Overflow", " 1.701412E+38 "],
    cmd "?1.70141183D38^0!" ["Overflow", " 1 "],
    cmd "?(-1.70141183D38)^2" ["Overflow", "-1.701412E+38 "],
    cmd "?1^1.70141183D38" ["Overflow", " 1 "],
    cmd "?0^(-1.70141183D38)" ["Overflow", "Division by zero", " 1.701412E+38 "],
    cmd "?1.70141183D38^1.70141183D38" ["Overflow", "Overflow", "Overflow", " 1.701412E+38 "],
    cmd "?(-1.70141183D38)^.5" ["Overflow", "Illegal function call"],
    cmd "?1.70141183D38^CINT(-1)" ["Overflow", " 1.701412E+38 "]]⟩,
  ⟨"VAL radix signs and stored overflow locations", [
    cmd "?VAL(\"-&H8000\")*1" [" 0 "],
    cmd "?VAL(\"+&HFF\")" [" 0 "],
    cmd "?VAL(\"-&O17\")" [" 0 "],
    cmd "?VAL(\"&H8000\")" ["-32768 "],
    cmd "?VAL(\"&HFFFF\")" ["-1 "],
    cmd "?VAL(\"&O177777\")" ["-1 "],
    edit "10 PRINT VAL(\"&H10000\")",
    cmd "RUN" ["Overflow in 10"],
    edit "10 PRINT VAL(\"&O200000\")",
    cmd "RUN" ["Overflow in 10"]]⟩,
  ⟨"columns after VAL and arithmetic warnings", [
    cmd "?\"x\";VAL(\"1E78\"),\"A\"" ["xOverflow", " 1.701412E+38               A"],
    cmd "?\"12345\";VAL(\"1D78\"),\"B\"" ["12345Overflow", " 1.701411834604692D+38      B"],
    cmd "?\"x\";VAL(\"1\"),\"A\"" ["x 1           A"],
    cmd "?\"x\";1/0,\"A\"" ["xDivision by zero", " 1.701412E+38               A"]]⟩,
  ⟨"FOR converts each clause before the next expression", [
    cmd "FOR I=\"a\" TO 1/0:NEXT" ["Type mismatch"],
    cmd "FOR I%=40000 TO 1/0:NEXT" ["Overflow"],
    cmd "FOR I#=1 TO 1/0:NEXT" ["Type mismatch"],
    cmd "FOR I#=1/0 TO 2:NEXT" ["Division by zero", "Type mismatch"],
    cmd "FOR I=\"a\" X:NEXT" ["Type mismatch"],
    cmd "FOR I=1 TO \"a\" X:NEXT" ["Type mismatch"],
    cmd "FOR I=1 TO \"a\" STEP 1/0:NEXT" ["Type mismatch"],
    cmd "FOR I=1 TO 2 STEP \"a\" X:NEXT" ["Type mismatch"],
    cmd "FOR I=1 TO 1:PRINT 5:NEXT LEN" ["Syntax error"],
    cmd "FOR I=1 TO 1:PRINT 5:NEXT THEN" ["Syntax error"],
    cmd "FOR I=1 TO 1:PRINT 5:NEXT 1" ["Syntax error"]]⟩,
  ⟨"LINE INPUT checks the destination before prompting and stores before a trailing error", [
    edit "LINE INPUT A$ X",
    answer "" "PRINT 5" ["Syntax error", "Ok"],
    cmd "?A$" ["PRINT 5"],
    edit "LINE INPUT \"Hey\";B$ X",
    answer "Hey" "PRINT 6" ["Syntax error", "Ok"],
    cmd "?B$" ["PRINT 6"],
    cmd "LINE INPUT \"hello\";Z X" ["Type mismatch"],
    cmd "LINE INPUT \"unterminated" ["Syntax error"],
    cmd "LINE INPUT \"U\"" ["Syntax error"],
    cmd "LINE INPUT \"Name\";Q" ["Type mismatch"]]⟩,
  ⟨"IF stops at the statement boundary", [
    cmd "IF :" ["Missing operand"],
    cmd "IF 1+: PRINT 12" ["Missing operand"],
    cmd "IF 2+'comment" ["Missing operand"],
    cmd "IF THEN PRINT 1" ["Syntax error"],
    cmd "IF 2>1 THEN ELSE PRINT 2",
    cmd "IF 0 THEN PRINT 1 ELSE ?2" [" 2 "],
    cmd "IF 1 THEN ?5:PRINT 4 ELSE ?6" [" 5 ", " 4 "]]⟩,
  margins]

end GWBasic.Tests.Transcripts
