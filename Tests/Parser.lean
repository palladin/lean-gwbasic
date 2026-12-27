import GWBasic.Language.Parser
import Tests.Syntax

namespace GWBasic.Tests

#guard (parseListing (include_str "../examples/hello.bas")).toOption == some printThenEnd
#guard (parseListing (include_str "../examples/loop.bas")).toOption == some printLoop
#guard (parseListing (include_str "../examples/silent.bas")).toOption == some selfJump

#guard (parseListing "30 eNd\r\n\n 10 print +2\n10 PRINT -7\r\n20\tgoTo 30").toOption ==
  some (.ofList [(10, .print (-7)), (20, .goto 30), (30, .endProgram)])
#guard (parseListing "  \n\t").toOption == some (.ofList [])
#guard (parseListing "10 print +42").toOption == some (.ofList [(10, .print 42)])
#guard (parseListing "10 GOTO 99").isOk

#guard !(parseListing "PRINT 42").isOk
#guard !(parseListing "10").isOk
#guard !(parseListing "10 PRINT").isOk
#guard !(parseListing "10 PRINT 42 17").isOk
#guard !(parseListing "10 PRINT x").isOk
#guard !(parseListing "10 GOTO").isOk
#guard !(parseListing "10 GOTO 10 20").isOk
#guard !(parseListing "10 GOTO -1").isOk
#guard !(parseListing "10 END 20").isOk
#guard !(parseListing "10 UNKNOWN").isOk

end GWBasic.Tests
