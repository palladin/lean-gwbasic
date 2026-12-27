import GWBasic

open GWBasic

private structure Options where
  file : String
  steps : Nat
  trace : Bool

private def defaultSteps := 1000

private def usage := String.intercalate "\n" [
  "lake exe gwbasic [--steps N] [--trace] FILE",
  "  FILE       Read a numbered BASIC listing from a file or - for stdin.",
  s!"  --steps N  Execute at most N statements (default {defaultSteps}).",
  "  --trace    Show step, printInt, and the final outcome.",
  "  --help     Show this help."
]

private def parseArgs (args : List String) (file : Option String := none)
    (steps : Nat := defaultSteps) (trace : Bool := false) : Except String Options := do
  match args with
  | [] =>
    let some name := file | throw "Missing BASIC file"
    return ⟨name, steps, trace⟩
  | "--trace" :: rest => parseArgs rest file steps true
  | "--steps" :: arg :: rest =>
    let some n := arg.toNat? | throw "--steps needs a nonnegative integer"
    parseArgs rest file n trace
  | ["--steps"] => throw "Missing number after --steps"
  | arg :: rest =>
    if arg != "-" && arg.startsWith "-" then throw s!"Unknown option '{arg}'"
    if file.isSome then throw "Expected only one BASIC file"
    parseArgs rest (some arg) steps trace

/-- Consume the interpreter's effect tree. Only PRINT contributes to normal output. -/
private def handle (trace : Bool) (tree : Freer BasicEffect (RunResult Outcome))
    (steps : Nat := 0) : IO UInt32 := do
  match tree with
  | .impure .step k =>
    if trace then IO.println s!"step #{steps + 1}"
    handle trace (k ()) (steps + 1)
  | .impure (.printInt value) k =>
    if trace then IO.println s!"printInt {value}" else IO.println value
    handle trace (k ()) steps
  | .pure (.done .halted) =>
    if trace then IO.println "halted"
    return 0
  | .pure (.done (.undefinedLine target)) =>
    (← IO.getStdout).flush
    IO.eprintln s!"Undefined line {target}"
    return 1
  | .pure .outOfFuel =>
    if trace then IO.println "outOfFuel"
    else
      (← IO.getStdout).flush
      IO.eprintln s!"Reached the statement limit ({steps}). Use --steps N to change it."
    return 0

private def runFile (opts : Options) : IO UInt32 := do
  let source ← if opts.file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile opts.file
  match parseListing source with
  | .error msg =>
    IO.eprintln s!"{opts.file}: {msg}"
    return 1
  | .ok listing =>
    handle opts.trace ((interpretListing listing).run opts.steps)

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  match parseArgs args with
  | .error msg =>
    IO.eprintln msg
    IO.eprintln usage
    return 2
  | .ok opts =>
    try runFile opts
    catch err =>
      IO.eprintln (toString err)
      return 1
