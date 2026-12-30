import GWBasic.Spec.Disk
import GWBasic.Proofs.Script
import GWBasic.Proofs.Text.Session

namespace GWBasic.Tests.TextMode

open Core Proofs

-- Unprotected disk records can contain NULs in the links, line numbers
-- and numeric payloads. Stop on the zero link, before DOS sector padding.
private def disk : ByteArray :=
  ⟨#[255, 1, 0, 10, 0, 0x91, 32, 0x1f, 0, 0, 0, 0, 0, 0, 0, 129, 0, 0, 0, 26, 42]⟩

#guard (Spec.Disk.read disk).toOption == some "10 PRINT 1#\n"
#guard !(Spec.Disk.read ⟨#[255, 1, 0, 10, 0, 0x1d, 0]⟩).isOk
#guard !(Spec.Disk.read ⟨#[254, 1]⟩).isOk

private def collect : Tree → Option (List UInt8)
  | .pure (.done (.ok ())) => some []
  | .impure (.writeByte b) k => (collect (k ())).map (b :: ·)
  | .impure .readKey k => collect (k .eof)
  | .impure .pollKey k => collect (k .idle)
  | .impure .checkBreak k => collect (k false)
  | .impure .step k | .impure (.notice _) k => collect (k ())
  | _ => none

private def output (source expected : String) (input := "") : Bool := Id.run do
  let .ok rows := Batch.read source | return false
  let script : Script.Input := ⟨input.toUTF8.data.toList, false⟩
  let tree := (Batch.run (Script.driver script Spec.Session.fileDriver) rows).run 256
  return collect tree == some expected.toUTF8.data.toList

#guard output "10 DEF SEG=0:PRINT PEEK(&H410) AND &H30:POKE &H410,48:PRINT PEEK(1040)"
  " 32 \r\n 48 \r\n"
#guard output "10 KEY OFF:SCREEN 0,1:WIDTH 40:CLS:COLOR 10,0:LOCATE 3,9,0:PRINT CHR$(218)+STRING$(3,196)"
  "\x1b[r\x1b[2J\x1b[H\x1b[2J\x1b[H\x1b[25;92m\x1b[40m\x1b[3;9H\x1b[?25l┌───\r\n"
#guard output "10 LINE INPUT \"Name \";N$:PRINT MID$(N$,2,3);LEN(N$);ASC(N$)"
  "Name A, B\r\n, B 4  65 \r\n" "A, B\n"
#guard output "10 K$=INKEY$:IF K$=\"\" THEN 10 ELSE PRINT ASC(K$)"
  " 27 \r\n" "\x1b"
#guard output "10 DEFDBL P:DIM LOANS(500,2):LOANS(500,2)=VAL(\"100000\")\n20 RATE=6/1200:MONTHS=30*12:P=LOANS(500,2)*RATE/(1#-1#/(1#+RATE)^MONTHS)\n30 PRINT USING \"####.##\";P"
  " 599.55\r\n"
#guard output "10 DIM S$(2):S$(0)=\"text\":S$(1)=\"next\":PRINT S$(0);S$(1)"
  "textnext\r\n"
#guard output "10 PRINT USING \"  ######.##\";99.55;500;99900.45"
  "      99.55     500.00   99900.45\r\n"
#guard output "10 PRINT USING \"[##.#]\";1.25,VAL(\"-2\");100;:PRINT \"!\""
  "[ 1.3][-2.0][%100.0]!\r\n"
#guard output "10 PRINT USING \"\" " "Illegal function call in 10\r\n"
#guard output "10 PRINT USING \"abc\" " "Syntax error in 10\r\n"
#guard output "10 PRINT USING \"abc\";1" "Illegal function call in 10\r\n"
#guard output "10 PRINT 2^(-3);-2^2;2^.5;1.005^360;1.005^360!;INT(-.1);VAL(\"&HFA\")"
  " .125 -4  1.414213  6.022582  6.022565 -1  250 \r\n"
#guard output "10 PRINT 100^64" "Overflow\r\n 1.701412E+38 \r\n"
#guard output "10 PRINT (-100)^65" "Overflow\r\n 1.701412E+38 \r\n"
#guard output "10 PRINT (-1E+14)^3" "Overflow\r\n-1.701412E+38 \r\n"
#guard output "10 PRINT (-1E+14)^3!" "Overflow\r\n 1.701412E+38 \r\n"
#guard output "10 ?1E+1#" " 10 \r\nSyntax error in 10\r\n"
#guard output "10 DIM A(1,2):A(2,1)=3" "Subscript out of range in 10\r\n"
#guard output "10 DIM A(5):DIM A(2)" "Duplicate Definition in 10\r\n"
#guard output "10 SCREEN 1" "Illegal function call in 10\r\n"

#guard output "10 PRINT INT" "Syntax error in 10\r\n"
#guard output "10 PRINT USING \"###\";" "Missing operand in 10\r\n"
#guard output "10 PRINT LEN(1,INKEY$)" "Syntax error in 10\r\n"
#guard output "10 PRINT A(-1)" "Illegal function call in 10\r\n"
#guard output "10 KEY OFF:CLS 0:CLS 1:CLS 2" "\x1b[r\x1b[2J\x1b[H\x1b[2J\x1b[H\x1b[2J\x1b[H"
#guard output "10 DIM A$(1):LINE INPUT \"N\";A$(1):PRINT A$(1)" "None\r\none\r\n" "one\n"
#guard output "10 DIM A$(234):PRINT B$" "Out of memory in 10\r\n"
#guard output "10 DIM A(15057)" ""
#guard output "10 DIM A(15058)" "Out of memory in 10\r\n"
#guard Spec.textSize (Spec.tokenize "DIM A(15057)") == 8
#guard Spec.textSize (Spec.tokenize "DATA DIM:KEY OFF") == 9
#guard Spec.textSize (Spec.tokenize "\"DIM\"") == 5
#guard Spec.textSize (Spec.tokenize "REM DIM") == 5
#guard Spec.textSize (Spec.tokenize "&HDEF") == 4

-- Exercise the CPU and the scripted proof checker on real key requests.
private def agrees (limit : Nat) : Bool :=
  let rows := ["10 A$=INKEY$:IF A$=\"\" THEN 10 ELSE PRINT A$".toUTF8.data.toList]
  Script.verify rows ⟨[65], false⟩ limit

#guard !agrees 1
#guard agrees 8

-- A checker which only tried idle, ASCII or printable keys would
-- incorrectly accept at least one of these deliberately different trees.
private def onPoll (bad : Option Poll) : Cycle Unit :=
  .impure .pollKey fun r =>
    let done : Cycle Unit := .pure (.done (.ok ()))
    if bad == some r then .impure (.writeByte 1) (fun _ => done) else done

private def checkPoll (bad : Option Poll) :=
  Validation.checkCycle (fun _ _ => false) (onPoll none) (onPoll bad)

#guard checkPoll none
#guard !checkPoll (some .idle)
#guard !checkPoll (some .closed)
#guard !checkPoll (some (.byte 0))
#guard !checkPoll (some (.byte 255))

private def terminal (s : String) (limit := 128) :=
  Text.checkSession (s.toUTF8.data.toList.filterMap Terminal.key?) limit

-- Text keywords end line-number mode even in an invalid numeric answer.
-- The overflowing exponent warns before the interpreter asks for a retry.
#guard terminal "INPUT A\nLIST,KEY,1E99\n10\n?A\nSYSTEM\n"
#guard terminal "10 INPUT A,B:PRINT A;B\nRUN\nLIST,KEY,1E99\n2,3\nSYSTEM\n"
#guard !terminal "?INT\n" 1
#guard terminal "?100^64\n?(-100)^65\n?(-1E+14)^3\n?(-1E+14)^3!\n"
#guard terminal "?MID$(\"x\",0,INKEY$)\n?A(-1,ASC(INKEY$))\n?STRING$(3,\"x\",INKEY$)\n"
-- STR$ formats while 540 bytes of pending double operands and brackets are live.
#guard terminal ("?" ++ String.join (List.replicate 45 "1#+(") ++ "VAL(STR$(2))" ++
  String.join (List.replicate 45 ")") ++ "\nSYSTEM\n") 512
#guard terminal "?&H1 AND 1\n?&H1 A\n?&H1 DEF\nSYSTEM\n"
#guard terminal "10 PRINT &H1A AND 1\nRUN\nSYSTEM\n"
#guard terminal "?TO(INKEY$)\n?THEN(1/0)\n?STEP(1/0)\nSYSTEM\n"
#guard terminal "10 PRINT 1+TO(INKEY$)\nRUN\n\nSYSTEM\n"
#guard terminal "?2^+3^2\n?2^++3^2\n?2^3^2\nSYSTEM\n"
#guard terminal "10 PRINT 2^+3^2\nRUN\nSYSTEM\n"
#guard terminal "?VAL(\"-&H8000\")*1\n?VAL(\"+&HFF\")\n?VAL(\"-&O17\")\n?VAL(\"&H8000\")\n?VAL(\"&HFFFF\")\n?VAL(\"&O177777\")\nSYSTEM\n"
#guard terminal "10 PRINT VAL(\"&H10000\")\nRUN\n10 PRINT VAL(\"&O200000\")\nRUN\nSYSTEM\n"
#guard terminal "?VAL(CHR$(11)+\"123\")\n?VAL(\"1\"+CHR$(12)+\"2\")\n?VAL(CHR$(13)+\"1\")\nSYSTEM\n"
-- A missing ')' is a syntax error even when converting the SPC argument would fail.
#guard terminal "?SPC(\"A\"\n?SPC(256\n?SPC(40000\n?SPC(1)\nSYSTEM\n"
#guard terminal "10 PRINT SPC(256\nRUN\n20 PRINT SPC(\"A\")\nRUN 20\nSYSTEM\n"

-- Exercise both halves of the CP437 output table, including the full block.
#guard terminal "10 FOR I%=128 TO 255:PRINT CHR$(I%);:NEXT I%\nRUN\nSYSTEM\n" 1024

-- Outside a PRINT item, SPC must fail before any poll or arithmetic warning.
#guard terminal "RUN SPC(INKEY$)\n?1+SPC(1/0)\n?SPC(1);42\nSYSTEM\n"
#guard terminal "10 PRINT LEN(SPC(INKEY$))\nRUN\n\nSYSTEM\n"
#guard terminal "?LEN(1,INKEY$)\n?USING \"###\";\nSYSTEM\n"
#guard terminal "?INT\n?A(-1)\nKEY OFF:CLS 0\nDIM E(2),E(1)\n?E(0)\nSYSTEM\n"
-- A reserved text keyword ends line-reference mode, even on a line
-- that can be stored and listed but would fail during execution.
#guard terminal "10 GOTO KEY 0011.250\n20 LIST USING 0011.250\nLIST\nSYSTEM\n"
#guard terminal "10 KEY&H10\n20 COLOR&O10\n30 PRINT CHR&H01\n40 DEF SEG&H10\n50 KEY?5\nLIST\nSYSTEM\n"
#guard terminal "10 KEY&H10\nEDIT 10\n\nRUN\n\nSYSTEM\n"
-- A reserved word is one token. A bad later range leaves earlier changes in place.
#guard terminal "L=123\nDEFDBL LEN\n?L\nSYSTEM\n"
#guard terminal "D=12\nE=13\nDEFDBL D,KEY\n?D\nDEFDBL E-LEN\n?E\nSYSTEM\n"
#guard terminal "10 L=123:DEFDBL LEN\nRUN\n\n?L\nSYSTEM\n"
#guard terminal "LOCATE 0,10\nLOCATE 3,2X\nSCREEN 2X\nCOLOR 1X\nSYSTEM\n"
#guard terminal "WIDTH 40X\nWIDTH 40,2X\nLOCATE 1,70\nSYSTEM\n"
#guard terminal "KEY OFF :CLS\nKEY ON :CLS\nSYSTEM\n"
#guard terminal "KEY OFF X\nCLS\nKEY ON+1\nCLS\nSYSTEM\n"
#guard terminal "10 KEY OFF X\nRUN\n\nCLS\nSYSTEM\n"
#guard terminal "PRINT +\"A\"\nPRINT -\"A\"\nPRINT -CHR$(65)\nSYSTEM\n"
#guard terminal "10 S$=\"abc\":?-(S$);++S$\nRUN\nSYSTEM\n"
#guard terminal "PRINT -INKEY$\nSYSTEM\n"
#guard terminal "CLS \"abc\"\nCLS 1,\nCLS ,\nCLS 1X\nCLS 1,2\nSYSTEM\n"
#guard terminal "DEF SEG=0\nDEF SEG=\"a\",7\n?PEEK(1040)\nDEF SEG=1,7\n?PEEK(1040)\nSYSTEM\n"
#guard terminal "POKE \"a\",INKEY$\nPOKE 12,34X\n?PEEK(12)\nSYSTEM\n"
-- Reuse one mask across temporary strings, width changes, and separator exits.
#guard terminal "10 PRINT USING \"[##.#]\";1.25,VAL(\"-2\");100;:PRINT \"!\"\nRUN\nSYSTEM\n"
#guard terminal "WIDTH 40\n?SPC(38);USING \"X##Y\";1,2;\n?USING \"#.\";3;\"a\"\nSYSTEM\n"
#guard terminal "?USING \"\"\n?USING \"abc\"\n?USING \"abc\";INKEY$\n?USING STRING$(25,35);INKEY$\nSYSTEM\n"
#guard terminal "PRINT USING 1;INKEY$\nPRINT \"Q\";USING \"##\";1\nPRINT USING \"##\";1;;2\nSYSTEM\n"
#guard terminal "PRINT CDBL(\"A\",1)\nPRINT CINT(\"a\",INKEY$)\nSYSTEM\n"
#guard terminal "PRINT \"a\"\\\"b\"\nPRINT \"a\"<>\"b\"\nPRINT \"a\"=<\"b\"\nSYSTEM\n"
#guard terminal "?40000 AND \"A\"\n?40000 OR \"\"\n?\"a\" AND 40000\nSYSTEM\n"
#guard terminal "?-1 AND 7\n?-32768 OR 3\n?7.5 AND 9\n?7.5 OR 2.5\n?-6 MOD 4\n?-6\\4\nSYSTEM\n"
#guard terminal "10 PRINT 40000 OR INKEY$\nRUN\nSYSTEM\n"
#guard terminal "?0^1E-20\n?0^0!\n?0^-1E-20\nSYSTEM\n"
#guard terminal "?1.70141183D38^0\n?1.70141183D38^0!\n?1^1.70141183D38\nSYSTEM\n"
#guard terminal "?1.70141183D38^1.70141183D38\n?(-1.70141183D38)^.5\nSYSTEM\n"
#guard terminal "?\"x\";VAL(\"1E78\"),\"A\"\n?\"12345\";VAL(\"1D78\"),\"B\"\n?\"x\";VAL(\"1\"),\"A\"\n?\"x\";1/0,\"A\"\nSYSTEM\n"
-- Long error transcripts need enough editor cycles for every key and reply.
#guard terminal "FOR I=\"a\" TO 1/0:NEXT\nFOR I%=40000 TO 1/0:NEXT\nFOR I#=1 TO 1/0:NEXT\nFOR I#=1/0 TO 2:NEXT\nFOR I=\"a\" X:NEXT\nFOR I=1 TO \"a\" X:NEXT\nFOR I=1 TO \"a\" STEP 1/0:NEXT\nFOR I=1 TO 2 STEP \"a\" X:NEXT\nFOR I=1 TO 1:PRINT 5:NEXT LEN\nFOR I=1 TO 1:PRINT 5:NEXT THEN\nFOR I=1 TO 1:PRINT 5:NEXT 1\nSYSTEM\n" 512
#guard terminal "LINE INPUT A$ X\nPRINT 5\n?A$\nLINE INPUT \"Hey\";B$ X\nPRINT 6\n?B$\nLINE INPUT \"hello\";Z X\nLINE INPUT \"unterminated\nLINE INPUT \"U\"\nLINE INPUT \"Name\";Q\nSYSTEM\n" 512
#guard terminal "IF :\nIF 1+: PRINT 12\nIF 2+'comment\nIF THEN PRINT 1\nIF 2>1 THEN ELSE PRINT 2\nIF 0 THEN PRINT 1 ELSE ?2\nIF 1 THEN ?5:PRINT 4 ELSE ?6\nSYSTEM\n" 512
#guard terminal "FOR I=\"a\" TO INKEY$:NEXT\nFOR I=1 TO \"a\" STEP INKEY$:NEXT\nSYSTEM\n"
#guard terminal "10 IF 1+:PRINT 3\nRUN\n\nSYSTEM\n"
#guard terminal "10 LINE INPUT \"N\";A$ X\nRUN\nTEST\n\n?A$\nSYSTEM\n"
-- RUN reaches the same poll as PRINT before checking the filename.
#guard terminal "RUN INKEY$\nSYSTEM\n"
#guard terminal "10 RUN INKEY$\nRUN\nSYSTEM\n"
#guard terminal "RUN A$\nRUN \"\"\nRUN \"A\"+1\nRUN CHR$(65)\nSYSTEM\n"
#guard terminal "10 PRINT \"X\"\n20 GOTO 10\nRUN\n"

end GWBasic.Tests.TextMode
