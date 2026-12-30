import Tests.PCBasic
import Tests.Mortgage

open GWBasic.Tests.PCBasic

/-- Exercise the public CLI with a numbered DOS text listing on stdin. -/
private def checkCase (exe : System.FilePath) (flags : Array String) (test : Case) : IO Unit := do
  let source := test.source.crlfToLf
  let input := (if source.endsWith "\n" then source else source ++ "\n").replace "\n" "\r\n"
  let result ← IO.Process.output { cmd := exe.toString, args := flags.push "-" } (some input)
  let stdout := test.stdout
  let stderr := (test.diagnostic.map (· ++ "\n")).getD ""
  let code : UInt32 := if test.diagnostic.isSome then 1 else 0
  unless result.exitCode == code && result.stdout.crlfToLf == stdout &&
      result.stderr.crlfToLf == stderr do
    let cmd := String.intercalate " " (exe.toString :: flags.toList ++ ["-"])
    throw <| IO.userError <| String.intercalate "\n" [
      s!"{cmd} disagreed with the PC-BASIC reference for",
      source,
      s!"Expected exit {code}, stdout {repr stdout}, stderr {repr stderr}",
      s!"Received exit {result.exitCode}, stdout {repr result.stdout}, stderr {repr result.stderr}"
    ]

/-- Reuse an existing binary, changing only the text on disk between runs.
Quoted text deliberately includes a prompt and a diagnostic. -/
private def checkFile (exe : System.FilePath) (flags : Array String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let path := dir / "runtime.bas"
    -- Split a CRLF across a native read and exercise ^Z in the next buffer.
    let boundary := String.ofList (List.replicate 4095 '\r') ++ "\n10\t? 17\x1aINVALID"
    let limit := "Reached the statement limit (4). Use --steps N to change it.\n"
    for (source, output, err) in [
        (boundary, "17\n", ""),
        ("20 ? 2\r10 ? 1\r20 ? 3\r", "1\n3\n", ""),
        ("10 ? \"Ok\":? \"Syntax error\":? \" 42 \"\n", "Ok\nSyntax error\n 42 \n", ""),
        ("10 CLS:? \"Answer\";42\n", "\x0cAnswer 42 \n", ""),
        ("10 ?1:GOTO 10\n", "1\n1\n", limit)] do
      IO.FS.writeFile path source
      let args := flags ++ #["--steps", "4", path.toString]
      let r ← IO.Process.output { cmd := exe.toString, args }
      unless r.exitCode == 0 && r.stdout == output && r.stderr == err do
        throw <| IO.userError s!"{exe} failed to run {repr source}, received {repr r.stdout}, {repr r.stderr}"

    -- The disk loader uses the interpreter's format buffer to expand
    -- single and double MBF payloads before submitting each line.
    let binary : ByteArray := ⟨#[255, 1, 0, 10, 0, 0x91, 32, 0x1d, 0, 0, 64, 129, 0,
      1, 0, 20, 0, 0x91, 32, 0x1f, 0, 0, 0, 0, 0, 0, 32, 130, 0, 0, 0, 26]⟩
    IO.FS.writeBinFile path binary
    let r ← IO.Process.output { cmd := exe.toString, args := flags.push path.toString }
    unless r.exitCode == 0 && r.stdout == " 1.5 \n 2.5 \n" && r.stderr.isEmpty do
      throw <| IO.userError s!"{exe} failed to load MBF constants, received {repr r.stdout}, {repr r.stderr}"

/-- An answer is read from stdin while the program comes from disk.
A short budget can expire after typing a digit, before pressing Enter. -/
private def checkInput (exe : System.FilePath) (flags : Array String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let path := dir / "factors.bas"
    IO.FS.writeFile path (include_str "examples/factors.bas")
    let run ← IO.Process.output { cmd := exe.toString, args := flags.push path.toString } (some "bad\r\n28\r\n")
    let want := "Number? bad\n?Redo from start\nNumber? 28\n1\n2\n4\n7\n14\n28\n"
    unless run.exitCode == 0 && run.stderr.isEmpty && run.stdout == want do
      throw <| IO.userError s!"{exe} failed INPUT, received {repr run.stdout}, {repr run.stderr}"
    let args := flags ++ #["--steps", "2", path.toString]
    let cut ← IO.Process.output { cmd := exe.toString, args } (some "28\n")
    unless cut.exitCode == 0 && cut.stdout == "Number? 2" &&
        cut.stderr == "Reached the statement limit (2). Use --steps N to change it.\n" do
      throw <| IO.userError s!"{exe} failed INPUT budget, received {repr cut.stdout}, {repr cut.stderr}"

/-- Exercise the native buffered write and the following diagnostic.
The printed text straddles the 2048-byte output boundary. -/
private def checkBufferedOutput (exe : System.FilePath) : IO Unit := do
  let text := String.ofList (List.replicate 69 'a')
  let rows := (List.range 32).map fun i => s!"{i+1} PRINT \"{text}\"\n"
  let input := String.join rows ++ "40 BAD\n"
  let r ← IO.Process.output { cmd := exe.toString, args := #["-"] } (some input)
  unless r.exitCode == 1 && r.stdout == String.join (List.replicate 32 (text ++ "\n")) &&
      r.stderr == "Syntax error in 40\n" do
    throw <| IO.userError s!"{exe} did not preserve stdout and stderr across a device flush"

def main (args : List String) : IO Unit := do
  let (native, rest) := match args with
    | "--native" :: path :: more => (some (System.FilePath.mk path), more)
    | _ => (none, args)
  let exe := ((← IO.appDir) / "gwbasic").addExtension System.FilePath.exeExtension
  if let ["--mortgage", path] := rest then
    return ← GWBasic.Tests.Mortgage.compare exe native path
  unless rest.isEmpty do
    throw <| IO.userError "Usage: lake exe compare_pcbasic [--native ./bin/gwbasic] [--mortgage FILE]"
  checkInput exe #[]
  checkInput exe #["--kraken"]
  checkFile exe #[]
  checkFile exe #["--kraken"]
  if let some bin := native then
    checkInput bin #[]
    checkFile bin #[]
    checkBufferedOutput bin
  for test in cases do
    checkCase exe #[] test
    checkCase exe #["--kraken"] test
    if let some bin := native then checkCase bin #[] test
  let tested := if native.isSome then "Lean, Kraken and native arm64" else "Lean and Kraken"
  IO.println s!"{tested} matched all {cases.length} recorded PC-BASIC cases."
