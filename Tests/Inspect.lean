import App.Inspect

namespace GWBasic.Tests.Inspect

open GWBasic.Proofs.Interactive

private def packed (src : String) := (GWBasic.Inspect.listing src).toOption.map (·.flatMap record)

#guard packed "20 ?2\n10 ?3\n10 ?1\n" ==
  some [10, 0, 0x91, 28, 1, 0, 0, 20, 0, 0x91, 28, 2, 0, 0]
#guard packed "10 ?1\n10\n" == some []
#guard !(GWBasic.Inspect.listing "PRINT 1").isOk

private def documentedPrograms : List String :=
  let notes := (include_str "../docs/GW-BASIC.md").crlfToLf
  ((notes.splitOn "\n```basic\n").drop 1).filterMap fun block => do
    let source :: _ :: _ := block.splitOn "\n```" | none
    return source

#guard documentedPrograms.length == 42
#guard documentedPrograms.all fun source => (GWBasic.Inspect.listing source).isOk

end GWBasic.Tests.Inspect
