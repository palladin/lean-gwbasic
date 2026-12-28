import GWBasic.Proofs.Replay
import GWBasic.Core.Display
import Tests.PCBasic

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
#guard checkSession (keys "10 PRINT 42\r20 GOTO 10\rRUN\r") 50
#guard checkSession (keys "10 ?7\rEDIT .\r\x089\rRUN\rLIST\rSYSTEM\r") 70
#guard checkSession (keys "10 BAD\rRUN\r\x08\x08\x08?99\rRUN\r") 49

-- Check the complete file effect trees in addition to the CLI transcripts.
#guard GWBasic.Tests.PCBasic.cases.all fun test =>
  (Batch.read test.source).toOption.any (checkFile · 50)

end GWBasic.Tests
