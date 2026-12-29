import GWBasic.Proofs.Correctness
import GWBasic.Core.Display
import Tests.PCBasic
import Tests.NumericInputs

namespace GWBasic.Tests

open GWBasic.Core GWBasic.Proofs.Validation

private def lines (ss : List String) : Batch.Rows := ss.map (·.toUTF8.data.toList)
private def keys (s : String) := s.toUTF8.data.toList.filterMap Terminal.key?

-- A successful comparison covers the interrupt branch *and* the normal branch.
private def onPoll (b : UInt8) : Cycle Unit :=
  .impure .checkBreak fun stop =>
    output [if stop then b else 42] (.pure (.done (.ok ())))

#guard !(checkCycle (fun _ _ => true) (onPoll 10) (onPoll 11))

-- The last printable byte must be checked too.
private def onKey (b : UInt8) : Cycle Unit :=
  .impure .readKey fun key =>
    output [if key == .text 126 (by decide) then b else 42] (.pure (.done (.ok ())))

#guard !(checkCycle (fun _ _ => true) (onKey 10) (onKey 11))
#guard !(checkFile (lines ["10 PRINT 42"]) 0)
#guard checkFile (lines ["10 PRINT 42"]) 1
#guard checkFile (lines ["10 GOTO 10"]) 6
#guard checkFile (lines ["10 PRINT 42", "20 GOTO 10"]) 10
#guard checkFile (lines ["10 PRINT 1;:RUN"]) 128
-- Erase A, submit a blank line, reject two invalid line numbers, then EOF.
#guard checkSession (keys "A\x08\r \r65530 ?1\r6 5 5 3 0\r") 32
#guard checkSession (keys "10 PRINT 42\r20 GOTO 10\rRUN\r") 50
#guard checkSession (keys "10 ?7\rEDIT .\r\x089\rRUN\rLIST\rSYSTEM\r") 70
#guard checkSession (keys "10 BAD\rRUN\r\x08\x08\x08?99\rRUN\r") 49

-- Inspect both answers to each break poll during typed evaluation.
#guard checkFile (lines ["10 A=1.5:PRINT A:GOTO 10"]) 12
#guard checkFile (lines ["10 A=1.7014118D38:?A"]) 3
#guard checkSession (keys "A%=-2.5\rA%=32768\r?A%\rSYSTEM\r") 42
#guard checkSession (keys "10 A#=.1#:?CSNG(A#)\rLIST\rRUN\rSYSTEM\r") 52

-- Exercise nested frames, type promotion and a loop with a changing scalar.
#guard checkFile (lines ["10 A%=1-A%:?A%:GOTO 10"]) 30
#guard checkFile (lines ["10 A%=32765", "20 A%=A%+1:?A%:GOTO 20"]) 30
#guard checkSession (keys "A%=40\r?A%+2;-(7-(3+1));1E38+1E38\rSYSTEM\r") 64
#guard checkSession (keys "10 ?CINT(1+2.5)-(-2)\rLIST\rRUN\rSYSTEM\r") 64

-- The first loop alternates signs immediately. The second grows until
-- overflow, then alternates between the two saturated double values.
#guard checkFile (lines ["10 A#=1.5", "20 A#=A#*2-3*A#:?A#:GOTO 20"]) 36
#guard checkFile (lines ["10 A#=1.5", "20 A#=3-A#*2:?A#:GOTO 20"]) 500
#guard checkSession (keys "10 ?1+2*3*4;(1+2)*3*4\rLIST\rRUN\r?1D38*2;5\rSYSTEM\r") 85

-- Fill a 255-byte source line with a long chain, a stack of unary signs,
-- or nested operations that must restore each saved left operand.
private def fullLines := [
  "10 ?" ++ String.join (List.replicate 125 "1+") ++ "1",
  "20 ?" ++ String.ofList (List.replicate 248 '-') ++ "1+2",
  "30 ?" ++ String.join (List.replicate 50 "1+(-") ++ "1" ++ String.ofList (List.replicate 50 ')'),
  "40 ?1+" ++ String.join (List.replicate 124 "1*") ++ "1",
  "50 ?" ++ String.join (List.replicate 41 "1+1*(") ++ "----1" ++ String.ofList (List.replicate 41 ')')]

#guard fullLines.all (·.utf8ByteSize == capacity)
#guard checkFile (lines fullLines) 8

-- These MBF payloads contain the bytes for space, colon, quote and NUL.
-- LIST and EDIT must consume each complete payload before scanning again.
#guard checkSession (keys "10 A=2.5!:B=1.453125!:C#=1.265625#\rLIST\rEDIT 10\r\rRUN\rSYSTEM\r") 85

-- Packed integer bytes may themselves be NUL, quote, colon or another
-- number marker. Exercise record scans, replacement, deletion and RUN.
#guard checkSession (keys "10 ?28;29;31;34;58;256\r20 ?32767%0\rLIST\rRUN\r10 ?0\r20\rRUN\rSYSTEM\r") 100
#guard checkSession (keys "?32767%0\r?&O99999\r?CINT(32768)+\rA=CINT(32768)x\rRUN CINT(32768)\rSYSTEM\r") 100

-- Keep line-reference digits separate across unknown names and '?'.
#guard checkSession (keys "10 RUN A 1%23456\r20 LIST ? 99999%\r30 GOTO 1.50\r40 LIST .005\rLIST\rRUN .5\rSYSTEM\r") 125

-- Check the complete file effect trees in addition to the CLI transcripts.
#guard GWBasic.Tests.PCBasic.cases.all fun test =>
  (Batch.read test.source).toOption.any (checkFile · 50)

-- Run each live numeric probe as a one-line stored program as well.
-- This comparison of the two effect trees needs no external executable.
#guard NumericInputs.suites.all fun (_, commands) =>
  commands.all fun command => checkFile (lines ["10 " ++ command]) 4

end GWBasic.Tests
