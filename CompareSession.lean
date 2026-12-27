import Tests.Transcripts
import GWBasic.Session.Protocol

open GWBasic.Tests.Transcripts

private def check (c : Case) (who got : String) : IO Unit := do
  unless got == c.transcript do
    let expected := c.transcript.splitOn "\r\n"
    let actual := got.splitOn "\r\n"
    for i in [:max expected.length actual.length] do
      if expected[i]? != actual[i]? then
        throw <| IO.userError
          s!"{c.name}, {who}, row {i+1}. Expected {repr expected[i]?}, got {repr actual[i]?}."

private def compareCli (who : String) (exe : System.FilePath) (c : Case) (args : Array String) : IO Unit := do
  let r ← IO.Process.output { cmd := exe.toString, args } (some c.input)
  let startup := "\x0c" ++ String.fromUTF8! (ByteArray.mk GWBasic.Session.banner.toArray)
  unless r.exitCode == 0 && r.stderr.isEmpty && r.stdout.startsWith startup do
    throw <| IO.userError s!"{c.name} failed with status {r.exitCode}, {repr r.stderr}"
  check c who (r.stdout.drop startup.length).copy

/-- An optional external oracle. Run the installed PC-BASIC CLI without
a display, in an isolated profile, typing the very same lines. The DOS
stream contains a non-printing FFh marker on prompts and diagnostics. -/
private def compareReference (exe : String) (c : Case) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let out := dir / "screen.txt"
    let keys := c.input.replace "\r\n" "\\r"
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
    check c "PC-BASIC" (String.intercalate "\r\n" (rows.drop 3))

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
    cmd "NEW", cmd "LIST"]⟩

def main (args : List String) : IO Unit := do
  let exe := ((← IO.appDir) / "gwbasic").addExtension System.FilePath.exeExtension
  let (native, flags) := match args with
    | "--native" :: path :: rest => (some (System.FilePath.mk path), rest)
    | _ => (none, args)
  let compareAll (c : Case) : IO Unit := do
    compareCli "Lean" exe c #[]
    compareCli "Kraken" exe c #["--kraken"]
    if let some bin := native then compareCli "native" bin c #[]
  let tested := if native.isSome then "Lean, Kraken and native arm64" else "Lean and Kraken"
  if flags == ["--capacity"] then
    compareAll fullWorkspace
    IO.println s!"{tested} filled all 60300 bytes, rejected expansion and insertion, and reused freed space."
    return
  let reference ← match flags with
    | [] => pure none
    | ["--pcbasic", path] => pure (some path)
    | _ => throw <| IO.userError "Usage: lake exe compare_session [--native ./bin/gwbasic] [--pcbasic /path/to/pcbasic | --capacity]"
  for c in cases do
    if let some path := reference then compareReference path c
    compareAll c
  let total := (cases.map (·.lines.length)).sum
  let mode := if reference.isSome then "live PC-BASIC" else "recorded PC-BASIC"
  IO.println s!"{tested} matched {mode} across {cases.length} sessions ({total} input lines)."
