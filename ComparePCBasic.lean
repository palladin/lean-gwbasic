import Tests.PCBasic

open GWBasic.Tests.PCBasic

/-- Exercise the public CLI with a numbered DOS text listing on stdin. -/
private def checkCase (exe : System.FilePath) (flags : Array String) (test : Case) : IO Unit := do
  let source := test.source.crlfToLf
  let input := (if source.endsWith "\n" then source else source ++ "\n").replace "\n" "\r\n"
  let result ← IO.Process.output { cmd := exe.toString, args := flags.push "-" } (some input)
  let stdout := String.join (test.output.map fun n => s!"{n}\n")
  let stderr := (test.diagnostic.map (· ++ "\n")).getD ""
  let code : UInt32 := if test.diagnostic.isSome then 1 else 0
  unless result.exitCode == code && result.stdout.crlfToLf == stdout &&
      result.stderr.crlfToLf == stderr do
    let cmd := String.intercalate " " ("gwbasic" :: flags.toList ++ ["-"])
    throw <| IO.userError <| String.intercalate "\n" [
      s!"{cmd} disagreed with the PC-BASIC reference for",
      source,
      s!"Expected exit {code}, stdout {repr stdout}, stderr {repr stderr}",
      s!"Received exit {result.exitCode}, stdout {repr result.stdout}, stderr {repr result.stderr}"
    ]

def main : IO Unit := do
  let exe := ((← IO.appDir) / "gwbasic").addExtension System.FilePath.exeExtension
  for test in cases do
    checkCase exe #[] test
    checkCase exe #["--kraken"] test
  IO.println s!"Lean and Kraken matched all {cases.length} recorded PC-BASIC cases."
