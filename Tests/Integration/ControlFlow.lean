import GWBasic.Core.Display
import GWBasic.Proofs.Correctness

namespace GWBasic.Tests.ControlFlow

open Core

private def session (script : String) (limit := 130) :=
  Proofs.Validation.checkSession (script.toUTF8.data.toList.filterMap Terminal.key?) limit

private def file (src : String) (limit := 80) :=
  (Batch.read src).toOption.any (Proofs.Validation.checkFile · limit)

/- Each decision compares complete cycles, including interrupts, the
editor's readKey requests and the break location on either branch. -/
#guard session (include_str "../../examples/factors.txt") 350
#guard session "INPUT \"N\";N%:PRINT N%\rbad\r2.5\rSYSTEM\r"
#guard session "INPUT \"Pair\";X%,Y#:?X%;Y#\r1\r1,2\rSYSTEM\r"
#guard session "INPUT X\r1.7014118D38\r?X\rSYSTEM\r"
#guard session "INPUT X\r&H10000\r-&H1\r42%\r1.2.3\r?X\rSYSTEM\r"
#guard session "FOR X=1.7014118D38 TO 1 STEP -1: ?X:END:NEXT\rSYSTEM\r"
#guard session "INPUT X:PRINT X\r5+2\r&HFF\rSYSTEM\r"
#guard session "10 INPUT N%\r20 PRINT N%\rRUN\r40000\rSYSTEM\r"
#guard session "INPUT A%,B%,C#\r-2.5,,1D30\r?A%;B%;C#\rSYSTEM\r"
#guard session "100 RETURN\rGOSUB 100 \"x:y\":PRINT 1\rGOSUB 100 \"x'y\":PRINT 2\rSYSTEM\r"
#guard session "100 RETURN\rGOSUB 100 \"unfinished:PRINT 3\rSYSTEM\r"
#guard session "100 RETURN\rGOSUB 100 REM :a=42\rGOSUB 100 DATA x'y:PRINT 8\rSYSTEM\r"
#guard session "10 IF 0 THEN 30 ELSE PRINT 42\rLIST\rEDIT 10\r\rRUN\rSYSTEM\r"
#guard session "10 RETURN\rGOSUB 10:PRINT 8\rSYSTEM\r"
#guard session "10 FOR I=1 TO 2\r20 NEXT J\rRUN\rSYSTEM\r"
#guard session "FOR I=1 TO 2:FOR J=1 TO 2:NEXT J ' ,i\rSYSTEM\r"
#guard session "FOR I=1 TO 2:FOR J=1 TO 2:NEXT J \"x,i\"\rSYSTEM\r"
#guard session "FOR I=1 TO 2:FOR J=1 TO 2:NEXT J DATA x,I\rSYSTEM\r"
#guard file "10 FOR I%=1 TO 2:FOR J%=1 TO 2:?I%;J%:NEXT J%,I%"
#guard file "10 FOR I=2 TO -2 STEP -.5\n20 IF I<0 THEN GOSUB 100\n30 NEXT\n40 END\n100 PRINT I:RETURN"
#guard file "10 FOR I%=5 TO 1:PRINT 9:NEXT I%:PRINT I%"
#guard file "10 FOR I=1 TO 2 STEP 0:IF I=1 THEN 20\n20 NEXT I"
#guard file "10 IF 0 THEN PRINT 161;139;130 ELSE IF 1 THEN 30\n20 BAD\n30 END"
#guard file "10 GOSUB 100:PRINT 9:END\n100 GOSUB 200:PRINT 2:RETURN\n200 PRINT 1:RETURN"
#guard file "10 GOSUB 10"

-- A full answer buffer must leave a pending call and its direct line intact.
private def fullAnswer := String.join (List.replicate 85 "1#,")

#guard fullAnswer.length == 255
#guard session ("100 INPUT I%:RETURN\rGOSUB 100:PRINT I%\r" ++ fullAnswer ++ "\r7\rSYSTEM\r") 420
#guard session "INPUT \"\";X,Y:PRINT X;Y\r1.2.3!,2#junk\rSYSTEM\r"
#guard session "100 INPUT A%:RETURN\rGOSUB 100:PRINT A%\rabc\r42\rSYSTEM\r"

-- The eleventh frame fails when storing the bound, before STEP or NEXT.
private def fullStack : String :=
  String.join ((List.range 10).map fun i => s!"{i+1} GOSUB {i+2}\n")

#guard file (fullStack ++ "11 FOR I=1 TO 5") 180
#guard file (fullStack ++ "11 FOR I=1 TO 5 STEP 1/0:NEXT I") 180
#guard file (fullStack ++ "11 FOR I=1 TO 1/0:NEXT I") 180
#guard file (fullStack ++ "11 FOR I=1 TO 5:NEXT J") 180
#guard file "10 IF 0 THEN IF 1 THEN PRINT 1 ELSE PRINT 2 ELSE PRINT 3"
#guard file "10 IF 0 THEN PRINT 161;139;130 ELSE 30\n20 BAD\n30 END"
#guard file "10 IF 1 GOTO 10"
#guard file "10 FOR I=1 TO 2:PRINT I"
#guard file "10 NEXT"
#guard file "10 RETURN"
#guard file "10 IF 1 THEN 99 ELSE PRINT 42"
#guard file "10 ?2.938736E-39/1;2.938736E-39/2;2.938736E-39/1#"
#guard file "10 ?1#/3;1/0;-7 MOD 3;5.5\\2.1:PRINT &H8000\\-1"
#guard !(file "10 FOR I=1 TO 10:PRINT I:NEXT" 3)

end GWBasic.Tests.ControlFlow
