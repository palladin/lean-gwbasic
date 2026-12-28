import Reference.Language.Syntax

namespace GWBasic.Reference.Tests

def printThenEnd : Listing :=
  .ofList [(10, .print (.literal 42)), (20, .endProgram)]

example : printThenEnd.first? = some 10 := rfl
example : printThenEnd.lookup? 10 = some (.print (.literal 42)) := rfl
example : printThenEnd.next? 10 = some 20 := rfl
example : printThenEnd.lookup? 20 = some .endProgram := rfl
example : printThenEnd.next? 20 = none := rfl

def printLoop : Listing :=
  .ofList [(10, .print (.literal 42)), (20, .goto 10)]

example : printLoop.lookup? 20 = some (.goto 10) := rfl

def variableCopy : Listing :=
  .ofList [
    (10, .assign 0 (.literal 42)),
    (20, .assign 1 (.variable 0)),
    (30, .assign 0 (.literal (-7))),
    (40, .print (.variable 1)),
    (50, .print (.variable 0)),
    (60, .endProgram)
  ]

def selfJump : Listing := .ofList [(10, .goto 10)]

def compound : Listing := .ofLines [
  (10, [.assign 0 (.literal 42), .print (.variable 0), .goto 30]),
  (20, [.invalid .missingOperand]),
  (30, [.assign 1 (.literal (-7)), .print (.variable 1), .skip]),
  (40, [.endProgram])]

example : compound.findLine? 10 = some 0 := rfl
example : compound.findLine? 30 = some 4 := rfl
example : compound.findLine? 35 = none := rfl
example : compound.next? 10 = some 20 := rfl
example : compound.lookup? 10 = some (.assign 0 (.literal 42)) := rfl

example : selfJump.lookup? 10 = some (.goto 10) := rfl
example : selfJump.next? 10 = none := rfl

-- A line entered twice has one position and the most recent statement.
private def edited : Listing :=
  .ofList [(30, .endProgram), (10, .print (.literal 1)), (10, .print (.literal (-7)))]

example : edited.statements = [(10, .print (.literal (-7))), (30, .endProgram)] := rfl
example : edited.next? 10 = some 30 := rfl
example : edited.lookup? 20 = none := rfl

example : (Listing.ofList []).first? = none := rfl
example : (Listing.ofList []).lookup? 0 = none := rfl
example : (Listing.ofList []).next? 0 = none := rfl

end GWBasic.Reference.Tests
