import GWBasic.Language.Syntax

namespace GWBasic.Tests

def printThenEnd : Listing :=
  .ofList [(10, .print 42), (20, .endProgram)]

example : printThenEnd.first? = some 10 := rfl
example : printThenEnd.lookup? 10 = some (.print 42) := rfl
example : printThenEnd.next? 10 = some 20 := rfl
example : printThenEnd.lookup? 20 = some .endProgram := rfl
example : printThenEnd.next? 20 = none := rfl

def printLoop : Listing :=
  .ofList [(10, .print 42), (20, .goto 10)]

example : printLoop.lookup? 20 = some (.goto 10) := rfl

def selfJump : Listing := .ofList [(10, .goto 10)]

example : selfJump.lookup? 10 = some (.goto 10) := rfl
example : selfJump.next? 10 = none := rfl

-- A line entered twice has one position and the most recent statement.
private def edited : Listing :=
  .ofList [(30, .endProgram), (10, .print 1), (10, .print (-7))]

example : edited.lines = [(10, .print (-7)), (30, .endProgram)] := rfl
example : edited.next? 10 = some 30 := rfl
example : edited.lookup? 20 = none := rfl

example : (Listing.ofList []).first? = none := rfl
example : (Listing.ofList []).lookup? 0 = none := rfl
example : (Listing.ofList []).next? 0 = none := rfl

end GWBasic.Tests
