import Reference.AArch64.Correctness
import Tests.Reference.Syntax

namespace GWBasic.Reference.Tests

open GWBasic.Reference.AArch64

-- Both effects take a Unit reply, so one path covers the entire tree. A machine
-- fault fails the comparison even if the spec exhausted its statement budget.
private def sameRun :
    Freer BasicEffect (RunResult Outcome) →
    ExecutionTree → Bool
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
#guard compareRuns variableCopy
#guard compareRuns compound
#guard compareRuns (.ofLines [(10, [.print (.literal 1), .goto 98]), (20, [.endProgram])])
#guard compareRuns (.ofLines [(10, [.print (.literal 1), .goto 10, .invalid .syntaxError])])
#guard compareRuns (.ofLines [(10, [.skip, .invalid .syntaxError])])
#guard compareRuns (.ofLines [(10, [.print (.literal 1)]), (20, [.invalid .missingOperand])])
#guard compareRuns (.ofList [(10, .assign 25 (.literal (-2^63))), (20, .goto 40),
  (30, .assign 25 (.literal 1)), (40, .assign 0 (.variable 25)), (50, .print (.variable 0)),
  (60, .goto 40)])
#guard compareRuns (.ofList [(1, .print (.variable 0)), (2, .assign 25 (.literal (2^63 - 1))),
  (3, .assign 25 (.variable 25)), (4, .print (.variable 25)), (5, .print (.variable 0))])
#guard compareRuns (.ofList [(10, .assign 0 (.variable 25))])
#guard compareRuns (.ofList [(1, .assign 0 (.literal 42)), (2, .goto 99)])
#guard compareRuns (.ofList [])
#guard compareRuns (.ofList [(10, .goto 20), (30, .endProgram)])
#guard compareRuns (.ofList [(0, .print (.literal (-7))), (31, .print (.literal 0))])
#guard compareRuns (.ofList [(10, .endProgram), (20, .goto 30)])
#guard compareRuns (.ofList [(10, .goto 30), (20, .print (.literal 999)), (30, .print (.literal 5)), (40, .goto 10)])
#guard compareRuns (.ofList [(0, .print (.literal (-2^63))), (1, .goto (2^64 - 1)),
                             (2^64 - 1, .print (.literal (2^63 - 1)))])
#guard compareRuns (.ofList [(0, .goto (2^64 - 1))])

-- Exercise memory reads and the exact boundary of the loaded region.
private def loadChecks : Bool := Id.run do
  let .ok s := load printLoop | return false
  return s.data.regs.X19 == listingBase && s.data.regs.X22 == 2 &&
    readLine? s 0 == some (10, .print (.literal 42)) && readLine? s 1 == some (20, .goto 10) &&
    (readLine? s 2).isNone && (Mem.loadBytes s.data.dmem (listingBase.toBitVec + 48) 1).isNone

#guard loadChecks
#guard !(load (.ofList [(10, .print (.literal (2^63)))])).isOk
#guard !(load (.ofList [(10, .goto (2^64))])).isOk
#guard !(load (.ofList [(2^64, .endProgram)])).isOk

-- A failed LDR must be reported as a machine fault.
private def detectsMissingMemory : Bool := Id.run do
  let .ok s := load printThenEnd | return false
  let broken := { s with data.dmem := ∅ }
  let .impure .step k := runKraken broken 1 | return false
  let .pure (.done (.error (.cpu _))) := k () | return false
  return true

#guard detectsMissingMemory

-- A corrupt record must reach the bad_opcode label with X9 preserved.
private def detectsBadOpcode : Bool := Id.run do
  let .ok s := load selfJump | return false
  let bytes := pack [⟨10, 99, 0⟩]
  let broken := { s with data.dmem := bytes.data.toList.At listingBase.toBitVec }
  let .impure .step k := runKraken broken 1 | return false
  let .pure (.done (.error (.invalidOpcode op))) := k () | return false
  return op == 99

#guard detectsBadOpcode

private def detectsBadErrorCode : Bool := Id.run do
  let .ok s := load selfJump | return false
  let bytes := pack [⟨10, 8, 123⟩]
  let broken := { s with data.dmem := bytes.data.toList.At listingBase.toBitVec }
  let .impure .step k := runKraken broken 1 | return false
  let .pure (.done (.error (.invalidErrorCode code))) := k () | return false
  return code == 123

#guard detectsBadErrorCode

-- Exhausting the machine guard is distinct from reaching the BASIC statement limit.
example (s : Kraken.AArch64.MachineState) (fuel : Nat) :
    (advance interpretKraken 0 s).run fuel = .pure (.done (.error .instructionLimit)) := rfl

-- Apply the general proofs to concrete loads, without sampling fuel budgets.
set_option maxRecDepth 2048 in
example : ∃ s, load variableCopy = .ok s ∧
    Agree (Except.ok <$> interpretListing variableCopy : Execution).run (runKraken s) :=
  ⟨_, rfl, listing_correct rfl⟩

example : ∃ s, load selfJump = .ok s ∧ Productive (runKraken s) := by
  refine ⟨_, rfl, ?_⟩
  have h := listing_correct (p := selfJump) rfl
  exact h.1.productive_right h.2

example : ∃ s, load printLoop = .ok s ∧ ∀ n : Nat,
    takeEvents n ((Except.ok <$> interpretListing printLoop : Execution).run n) =
      takeEvents n (runKraken s (n + 7)) := by
  exact ⟨_, rfl, fun n => (listing_prefixes rfl n n (n + 7) (by omega) (by omega)).2⟩

example : ∃ s, load printThenEnd = .ok s ∧ ∀ fuel,
    runKraken s fuel = (Except.ok <$> interpretListing printThenEnd : Execution).run fuel :=
  ⟨_, rfl, runKraken_eq rfl⟩

end GWBasic.Reference.Tests
