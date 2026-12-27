import GWBasic.Interpreter.Productivity
import Tests.Syntax

namespace GWBasic.Tests

private abbrev Trace := Freer BasicEffect (RunResult Outcome)

private def step (rest : Trace) : Trace := .impure .step fun _ => rest
private def output (n : Int) (rest : Trace) : Trace := .impure (.printInt n) fun _ => rest
private def halted : Trace := .pure (.done .halted)
private def exhausted : Trace := .pure .outOfFuel

-- A PRINT emits two events while spending one statement's worth of fuel.
example : (interpretListing printThenEnd).run 0 = exhausted := rfl
example : (interpretListing printThenEnd).run 1 = step (output 42 exhausted) := rfl
example : (interpretListing printThenEnd).run 2 = step (output 42 (step halted)) := rfl

example : (interpretListing printLoop).run 3 =
    step (output 42 (step (step (output 42 exhausted)))) := rfl
example : (interpretListing selfJump).run 3 = step (step (step exhausted)) := rfl

-- The third step reaches the observation boundary. Looking one event further
-- reveals the same run's exhausted budget.
example : Complete (takeEvents 3 ((interpretListing selfJump).run 3)) := by
  intro _ _ _
  exact True.intro
example : ¬ Complete (takeEvents 4 ((interpretListing selfJump).run 3)) :=
  fun h => h () () ()

-- A forward jump skips line 20 and END prevents line 50 from executing.
private def jump : Listing :=
  .ofList [(10, .goto 30), (20, .print (.literal 99)), (30, .print (.literal (-7))), (40, .endProgram), (50, .print (.literal 0))]

example : (interpretListing jump).run 5 = step (step (output (-7) (step halted))) := rfl

-- A missing target fails in the GOTO itself, even on the last unit of fuel.
example : (interpretListing (.ofList [(10, .goto 20), (30, .endProgram)])).run 1 =
    step (.pure (.done (.undefinedLine 20))) := rfl

example : (interpretListing (.ofList [])).run 0 = halted := rfl
example : (interpretListing (.ofList [(30, .print (.literal 5))])).run 1 = step (output 5 halted) := rfl

-- Each assignment spends one step. The copy keeps the old value of A.
example : (interpretListing variableCopy).run 6 =
    step (step (step (step (output 42 (step (output (-7) (step halted))))))) := rfl
example : (interpretListing variableCopy).run 3 = step (step (step exhausted)) := rfl
example : (interpretListing (.ofList [(10, .print (.variable 25))])).run 1 =
    step (output 0 halted) := rfl
example : (interpretListing (.ofList [(10, .assign 0 (.literal 12))])).run 1 =
    step halted := rfl

end GWBasic.Tests
