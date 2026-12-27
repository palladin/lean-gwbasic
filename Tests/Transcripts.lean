/-!
Text sessions captured from PC-BASIC 2.0.8, GW-BASIC preset, 80 columns.
Each exchange is a typed line and the complete lines displayed after
Enter. A successful edit has no response. Preserve all numeric padding.
-/

namespace GWBasic.Tests.Transcripts

abbrev Exchange := String × List String

def edit (line : String) : Exchange := (line, [])
def cmd (line : String) (rows : List String := []) : Exchange := (line, rows ++ ["Ok"])

structure Case where
  name : String
  lines : List Exchange

def Case.input (c : Case) := String.join ((c.lines.map (·.1) ++ ["SYSTEM"]).map (· ++ "\r\n"))

def Case.transcript (c : Case) :=
  let rows := ["Ok"] ++ (c.lines.flatMap fun (line, reply) => line :: reply) ++ ["SYSTEM"]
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

def cases : List Case := [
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
  margins]

end GWBasic.Tests.Transcripts
