import GWBasic.AArch64.Invariant
import GWBasic.AArch64.Runner
import GWBasic.Interpreter.Interpret
import Tests.Syntax

namespace GWBasic.Tests

open AArch64

-- Both effects take a Unit reply, so one path covers the entire tree. A machine
-- fault fails the comparison even if the spec exhausted its statement budget.
private def sameRun :
    Freer BasicEffect (RunResult Outcome) →
    Freer BasicEffect (RunResult (Except String Outcome)) → Bool
  | .pure .outOfFuel, .pure .outOfFuel => true
  | .pure (.done a), .pure (.done (.ok b)) => decide (a = b)
  | .impure .step k, .impure .step l => sameRun (k ()) (l ())
  | .impure (.printInt a) k, .impure (.printInt b) l => a == b && sameRun (k ()) (l ())
  | _, _ => false

private def compareRuns (p : Listing) : Bool :=
  match load p with
  | .error _ => false
  | .ok s => [0, 1, 2, 3, 5, 10].all fun n =>
      sameRun ((interpretListing p).run n) (runKraken s n)

#guard compareRuns printThenEnd
#guard compareRuns printLoop
#guard compareRuns selfJump
#guard compareRuns (.ofList [])
#guard compareRuns (.ofList [(10, .goto 20), (30, .endProgram)])
#guard compareRuns (.ofList [(0, .print (-7)), (31, .print 0)])
#guard compareRuns (.ofList [(10, .endProgram), (20, .goto 30)])
#guard compareRuns (.ofList [(10, .goto 30), (20, .print 999), (30, .print 5), (40, .goto 10)])
#guard compareRuns (.ofList [(0, .print (-2^63)), (1, .goto (2^64 - 1)),
                             (2^64 - 1, .print (2^63 - 1))])
#guard compareRuns (.ofList [(0, .goto (2^64 - 1))])

-- Exercise memory reads and the exact boundary of the loaded region.
private def loadChecks : Bool := Id.run do
  let .ok s := load printLoop | return false
  return s.data.regs.X19 == listingBase && s.data.regs.X22 == 2 &&
    readLine? s 0 == some (10, .print 42) && readLine? s 1 == some (20, .goto 10) &&
    (readLine? s 2).isNone && (Mem.loadBytes s.data.dmem (listingBase.toBitVec + 48) 1).isNone

#guard loadChecks
#guard !(load (.ofList [(10, .print (2^63))])).isOk
#guard !(load (.ofList [(10, .goto (2^64))])).isOk
#guard !(load (.ofList [(2^64, .endProgram)])).isOk

-- A failed LDR must be reported as a machine fault.
private def detectsMissingMemory : Bool := Id.run do
  let .ok s := load printThenEnd | return false
  let broken := { s with data.dmem := ∅ }
  let .impure .step k := runKraken broken 1 | return false
  let .pure (.done (.error _)) := k () | return false
  return true

#guard detectsMissingMemory

end GWBasic.Tests
