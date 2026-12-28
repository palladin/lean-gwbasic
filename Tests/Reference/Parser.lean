import Reference.Language.Parser
import Tests.Reference.Syntax

namespace GWBasic.Reference.Tests

#guard (parseListing (include_str "../../examples/hello.bas")).toOption == some printThenEnd
#guard (parseListing (include_str "../../examples/loop.bas")).toOption == some printLoop
#guard (parseListing (include_str "../../examples/silent.bas")).toOption == some selfJump

#guard (parseListing (include_str "../../examples/let.bas")).toOption == some variableCopy
#guard (parseListing "10 LeT z=+4\n20 let A =z\n30 PRINT a").toOption ==
  some (.ofList [(10, .assign 25 (.literal 4)), (20, .assign 0 (.variable 25)),
                 (30, .print (.variable 0))])

#guard (parseListing "30 eNd\r\n\n 10 print +2\n10 PRINT -7\r\n20\tgoTo 30").toOption ==
  some (.ofList [(10, .print (.literal (-7))), (20, .goto 30), (30, .endProgram)])
#guard (parseListing "  \n\t").toOption == some (.ofList [])
#guard (parseListing "10 print +42").toOption == some (.ofList [(10, .print (.literal 42))])
#guard (parseListing "10 GOTO 99").isOk

#guard (parseListing (include_str "../../examples/compound.bas")).toOption == some compound
#guard (parseListing "10 PRINT 42 17").toOption == some (.ofList [(10, .print (.literal 4217))])
#guard (parseListing "10 PRINT x").toOption == some (.ofList [(10, .print (.variable 23))])
#guard (parseListing "10 LET A=+-1").toOption == some (.ofList [(10, .assign 0 (.literal (-1)))])
#guard (parseListing "10 GOTO 10 20").toOption == some (.ofList [(10, .goto 1020)])
#guard (parseListing "10 GO  TO30:END").toOption == some (.ofLines [(10, [.goto 30, .endProgram])])
#guard (parseListing "10 GOTO 65530").toOption == some (.ofList [(10, .goto 6553)])
#guard (parseListing "10 PRINT (-&H8000):?&17").toOption ==
  some (.ofLines [(10, [.print (.literal 32768), .print (.literal 15)])])
#guard (parseListing "10 REM ?1:?2\n20 DATA \"x:y\":?2").toOption ==
  some (.ofLines [(10, [.skip]), (20, [.skip, .print (.literal 2)])])
#guard (parseListing "10 PRINT 1:PRINT 2\n20 END\n10 ?3\n20").toOption ==
  some (.ofList [(10, .print (.literal 3))])
#guard (parseListing "10 A%=3\n10 END").toOption == some (.ofList [(10, .endProgram)])
#guard (parseListing "10 ::").toOption == some (.ofList [(10, .skip)])

-- These are legal to store. Only reaching the erroneous statement raises ERR.
#guard ["LET 1=2", "LET A B", "LET A==B", "GOTO", "GOTO -1", "END 20", "UNKNOWN"].all
  fun s => (parseListing ("10 " ++ s)).toOption == some (.ofList [(10, .invalid .syntaxError)])
#guard ["LET A =", "A=1-", "A=(1+", "PRINT 1+", "PRINT 1 MOD", "PRINT 1>="].all
  fun s => (parseListing ("10 " ++ s)).toOption == some (.ofList [(10, .invalid .missingOperand)])

-- Input errors and unsupported language features are separate.
#guard !(parseListing "PRINT 42").isOk
#guard !(parseListing "10").isOk
#guard !(parseListing "10 PRINT").isOk
#guard !(parseListing "10 PRINT ;1").isOk
#guard !(parseListing "10 PRINT #1,2").isOk
#guard !(parseListing "10 PRINT xx").isOk
#guard !(parseListing "10 LET AB=2").isOk
#guard !(parseListing "10 LET A=1+2").isOk
#guard !(parseListing "10 LET A=Z1").isOk
#guard !(parseListing "10 PRINT A%").isOk
#guard !(parseListing "10 PRINT 1.5").isOk
#guard !(parseListing "10 PRINT \"HELLO\"").isOk

end GWBasic.Reference.Tests
