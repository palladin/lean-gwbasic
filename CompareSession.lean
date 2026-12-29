import Tests.Transcripts
import Tests.NumericInputs
import GWBasic.Core.Effects

open GWBasic.Tests.Transcripts

private def check (name want who got : String) : IO Unit := do
  unless got == want do
    let expected := want.splitOn "\r\n"
    let actual := got.splitOn "\r\n"
    for i in [:max expected.length actual.length] do
      if expected[i]? != actual[i]? then
        throw <| IO.userError
          s!"{name}, {who}, row {i+1}. Expected {repr expected[i]?}, got {repr actual[i]?}."

private def compareCli (name input want who : String)
    (exe : System.FilePath) (args : Array String) : IO Unit := do
  let r ← IO.Process.output { cmd := exe.toString, args } (some input)
  let startup := "\x0c" ++ String.fromUTF8! (ByteArray.mk GWBasic.Core.banner.toArray)
  unless r.exitCode == 0 && r.stderr.isEmpty && r.stdout.startsWith startup do
    throw <| IO.userError s!"{name} failed with status {r.exitCode}, {repr r.stderr}"
  check name want who (r.stdout.drop startup.length).copy

/-- An optional external oracle. Run the installed PC-BASIC CLI without
a display, in an isolated profile, typing the very same lines. The DOS
stream contains a non-printing FFh marker on prompts and diagnostics. -/
private def reference (exe input : String) : IO String :=
  IO.FS.withTempDir fun dir => do
    let out := dir / "screen.txt"
    let keys := (input.replace "\\" "\\\\").replace "\r\n" "\\r"
    let r ← IO.Process.output {
      cmd := exe
      args := #["--interface=none", "--sound=none", "--preset=gwbasic",
        s!"--keys={keys}", s!"--output={out}"]
      env := #[("HOME", some dir.toString)]
      cwd := some dir
    }
    unless r.exitCode == 0 do throw <| IO.userError r.stderr
    let raw ← IO.FS.readBinFile out
    let some text := String.fromUTF8? (ByteArray.mk (raw.data.filter (· != 255)))
      | throw <| IO.userError "Unexpected bytes in the PC-BASIC transcript"
    let rows := text.splitOn "\r\n"
    -- Skip only the implementation/version, copyright and memory lines.
    return String.intercalate "\r\n" (rows.drop 3)

/-- The private workspace stores a line number in two bytes, a REM token,
a space, the comment and a terminator. Fill all 239 × 252 + 72 bytes of
program space. A failed insertion must leave the final record intact. -/
private def fullWorkspace : Case :=
  let long := " REM " ++ String.ofList (List.replicate 247 'x')
  let fill := (List.range 239).map fun i => edit (toString (100 + i) ++ long)
  let last := "339 REM " ++ String.ofList (List.replicate 67 'y')
  ⟨"full workspace", fill ++ [edit last, cmd "340 PRINT 17" ["Out of memory"],
    cmd (last ++ "z") ["Out of memory"], cmd "LIST 339-" [last],
    edit "339", edit "340 PRINT 17", cmd "RUN 340" [" 17 "],
    -- Finding NEXT must scan all 60,228 bytes of intervening records.
    edit "10 FOR I%=2 TO 1", edit "340 NEXT I%:PRINT 17", cmd "RUN" [" 17 "],
    cmd "NEW", cmd "LIST"]⟩

def main (args : List String) : IO Unit := do
  let exe := ((← IO.appDir) / "gwbasic").addExtension System.FilePath.exeExtension
  let (native, flags) := match args with
    | "--native" :: path :: rest => (some (System.FilePath.mk path), rest)
    | _ => (none, args)
  let compareAll (name input want : String) : IO Unit := do
    let compare := compareCli name input want
    compare "Lean" exe #[]
    compare "Kraken" exe #["--kraken"]
    if let some bin := native then compare "native" bin #[]
  let tested := if native.isSome then "Lean, Kraken and native arm64" else "Lean and Kraken"
  if flags == ["--capacity"] then
    compareAll fullWorkspace.name fullWorkspace.input fullWorkspace.transcript
    IO.println s!"{tested} filled all 60300 bytes, rejected expansion and insertion, reused freed space and found NEXT across 60228 bytes."
    return
  if let ["--pcbasic", path, "--numeric"] := flags then
    let suites := GWBasic.Tests.NumericInputs.suites
    for (name, lines) in suites do
      let input := String.intercalate "\r\n" (lines ++ ["SYSTEM", ""])
      compareAll name input (← reference path input)
    let count := (suites.map (·.2.length)).sum
    IO.println s!"{tested} matched live PC-BASIC on {count} numeric commands."
    return
  let oracle ← match flags with
    | [] => pure none
    | ["--pcbasic", path] => pure (some path)
    | _ => throw <| IO.userError "Usage: lake exe compare_session [--native ./bin/gwbasic] [--pcbasic /path/to/pcbasic [--numeric] | --capacity]"
  for c in cases do
    if let some path := oracle then check c.name c.transcript "PC-BASIC" (← reference path c.input)
    compareAll c.name c.input c.transcript
  let total := (cases.map (·.lines.length)).sum
  let mode := if oracle.isSome then "live PC-BASIC" else "recorded PC-BASIC"
  IO.println s!"{tested} matched {mode} across {cases.length} sessions ({total} input lines)."
