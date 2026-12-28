import GWBasic.Core.Effects
import Tests.Transcripts

/-! Compare the compiled Lean specification and the native Kraken interpreter.
Both read BASIC at runtime. Build, input generation and checks are outside the timer. -/

open System GWBasic.Tests.Transcripts

private def steps := 1000000
private def rounds := 7
private def sessions := 1000

private structure Run where
  args : Array String := #[]
  input : Option ByteArray := none
  stdout : ByteArray := .empty
  stderr : ByteArray := .empty

private def timed (exe : FilePath) (run : Run) : IO Nat := do
  let start ← IO.monoNanosNow
  let out ← IO.Process.binOutput { cmd := exe.toString, args := run.args } run.input
  let elapsed := (← IO.monoNanosNow) - start
  unless out.exitCode == 0 && out.stdout == run.stdout && out.stderr == run.stderr do
    throw <| IO.userError <| String.intercalate "\n" [
      s!"{exe} {run.args} failed validation with exit code {out.exitCode}",
      s!"Received {out.stdout.size} stdout bytes, expected {run.stdout.size}",
      String.fromUTF8Lossy out.stderr]
  return elapsed

private def fileRun (path : FilePath) (limit : Nat) (output := "") : Run :=
  { args := #["--steps", toString limit, path.toString]
    stdout := output.toUTF8
    stderr := s!"Reached the statement limit ({limit}). Use --steps N to change it.\n".toUTF8 }

private def session (count : Nat) : Run :=
  let edits := [edit "10 A%=40", edit "20 PRINT A%+2",
    cmd "LIST" ["10 A%=40", "20 PRINT A%+2"], cmd "RUN" [" 42 "], cmd "NEW"]
  let script : Case := ⟨"session", (List.replicate count edits).flatten⟩
  let banner := ByteArray.mk (12 :: GWBasic.Core.banner).toArray
  { input := some script.input.toUTF8, stdout := banner ++ script.transcript.toUTF8 }

private structure Workload where
  name : String
  baseline : Run
  full : Run

private def listing (dir : FilePath) (name source : String) (init := 0)
    (output := "") : IO Workload := do
  let path := dir / (name ++ ".bas")
  IO.FS.writeFile path source
  return ⟨name, fileRun path init, fileRun path (init + steps) output⟩

private def workloads (dir spec native : FilePath) : IO (List Workload) := do
  let jump ← listing dir "GOTO" "10 GOTO 10\n"
  let print ← listing dir "PRINT" "10 PRINT 42\n20 GOTO 10\n" 0
    (String.join (List.replicate (steps / 2) "42\n"))
  let mut cases := [jump]
  for (name, suffix) in [("Integer", "%"), ("Single", "!"), ("Double", "#")] do
    let var := "A" ++ suffix
    let add := s!"7{suffix}-{var}+3{suffix}"
    let mul := s!"{var}*-1{suffix}"
    for (label, start, expr, expected) in [(name, 1, add, "9\n1\n"),
        ("Mul " ++ suffix, 3, mul, "-3\n3\n")] do
      let body := s!"10 {var}={start}{suffix}\n20 {var}={expr}\n"
      -- Check two successive values before timing the silent loop.
      let probe := dir / "probe.bas"
      IO.FS.writeFile probe (body ++ s!"30 PRINT {var}\n40 GOTO 20\n")
      for exe in [spec, native] do
        discard <| timed exe (fileRun probe 7 expected)
      cases := cases ++ [← listing dir label (body ++ "30 GOTO 20\n") 1]
  return cases ++ [print, ⟨"Session", session 0, session sessions⟩]

private def median (times : List Nat) : Nat :=
  times.mergeSort[times.length / 2]!

private def decimal (n d : Nat) : String :=
  let scaled := (100 * n + d / 2) / d
  let pad := if scaled % 100 < 10 then "0" else ""
  s!"{scaled / 100}.{pad}{scaled % 100}"

private def row (label : String) (values : List String) : IO Unit := do
  let spaces (n : Nat) := String.ofList (List.replicate n ' ')
  let cells := values.map fun v => spaces (max 1 (10 - v.length)) ++ v
  IO.println (label ++ spaces (8 - label.length) ++ String.join cells)
  (← IO.getStdout).flush

private def benchmark (spec native : FilePath) (w : Workload) : IO Unit := do
  let sample (exe : FilePath) := do
    let base ← timed exe w.baseline
    let full ← timed exe w.full
    return (base, full)
  for exe in [spec, native] do discard <| sample exe
  let mut leanTimes := []
  let mut nativeTimes := []
  for i in [:rounds] do
    let first := i % 2 == 0
    let a ← sample (if first then spec else native)
    let b ← sample (if first then native else spec)
    leanTimes := (if first then a else b) :: leanTimes
    nativeTimes := (if first then b else a) :: nativeTimes
  let stats (times : List (Nat × Nat)) :=
    (median (times.map Prod.fst), median (times.map Prod.snd))
  let (lb, lf) := stats leanTimes
  let (nb, nf) := stats nativeTimes
  unless lb < lf && nb < nf do throw <| IO.userError s!"{w.name} did not exceed baseline"
  let columns := [lb, lf, nb, nf, lf - lb, nf - nb].map (decimal · 1000000)
  row w.name (columns ++ [decimal (lf - lb) (nf - nb) ++ "x"])

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  let bin ← IO.appDir
  let spec := bin / "gwbasic"
  let native ← match args with
    | [] => do
      let exe := dir / "kraken"
      discard <| IO.Process.run {cmd := (bin / "native").toString, args := #["-o", exe.toString]}
      pure exe
    | ["--native", path] => pure (FilePath.mk path)
    | _ => throw <| IO.userError "Usage: lake exe bench [--native ./bin/gwbasic]"
  IO.println "Compiled Lean spec vs native Kraken arm64"
  IO.println s!"{steps} BASIC statements or {sessions} edit/LIST/RUN/NEW sequences."
  IO.println s!"Medians of {rounds} runs in ms. Net = full minus baseline. Speedup = ratio of net times."
  row "Case" ["Spec base", "Spec full", "Arm base", "Arm full", "Spec net", "Arm net", "Speedup"]
  for w in ← workloads dir spec native do
    benchmark spec native w
