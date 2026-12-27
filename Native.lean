import GWBasic.Session.Native.Assembly

/-! Build one standalone GW-BASIC interpreter. Only the resulting executable
takes BASIC input. -/

private def usage := String.intercalate "\n" [
  "lake exe native             Build bin/gwbasic for macOS arm64",
  "lake exe native -o PATH     Write the interpreter to a new path",
  "lake exe native --asm       Print the interpreter assembly",
  "Run ./bin/gwbasic for the prompt or ./bin/gwbasic FILE to load and run a listing."
]

private def build (out : System.FilePath) : IO Unit := do
  if ← out.isDir then throw (IO.userError s!"{out} is a directory. Choose an executable path.")
  IO.FS.withTempDir fun dir => do
    let asm := dir / "Interpreter.s"
    IO.FS.writeFile asm GWBasic.Session.Native.source
    -- Lake puts Lean's bundled clang first. The Darwin driver selects the system SDK.
    let result ← IO.Process.output {
      cmd := "/usr/bin/clang"
      args := #["-arch", "arm64", asm.toString, "-o", out.toString]
    }
    unless result.exitCode == 0 do throw (IO.userError result.stderr)
    IO.println s!"Built {out}"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--help"] => IO.println usage
    | ["--asm"] => IO.print GWBasic.Session.Native.source
    | [] =>
      IO.FS.createDirAll "bin"
      build "bin/gwbasic"
    | ["-o", path] =>
      if ← System.FilePath.pathExists path then throw (IO.userError s!"Output already exists: {path}")
      build path
    | _ =>
      IO.eprintln usage
      return 2
    return 0
  catch err =>
    IO.eprintln (toString err)
    return 1
