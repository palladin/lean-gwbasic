import App
import GWBasic.Spec
import GWBasic.AArch64.Batch

open GWBasic

private def defaultSteps := 1000

private inductive Backend where
  | lean
  | kraken

private structure RunOptions where
  backend : Backend := .lean
  steps : Option Nat := none
  trace : Bool := false

private inductive Command where
  | run (options : RunOptions)
  | dump
  | tokens

private def usage := String.intercalate "\n" [
  "lake exe gwbasic [--kraken] [--steps N] [--trace] [FILE]",
  "lake exe gwbasic --dump FILE",
  "lake exe gwbasic --tokens FILE",
  "  No FILE    Start a text session. Use PRINT, CLS, numbered lines, EDIT, LIST, RUN, NEW.",
  "             Ctrl-C interrupts RUN. SYSTEM or Ctrl-D exits at the prompt.",
  "  FILE       Run a numbered BASIC listing from a file or - for stdin.",
  "  --kraken   Execute the AArch64 interpreter through Kraken.",
  s!"  --steps N  Limit session cycles or file cycles (file default {defaultSteps}).",
  "  --trace    Show interpreter events.",
  "  --dump     Show the packed bytes of each stored line.",
  "  --tokens   Show the stored tokens of each line.",
  "  --help     Show this help."
]

/-- Keep track of explicit run flags until the whole command is parsed.
Even an explicit default such as `--steps 1000` conflicts with `--dump`. -/
private def parseArgs (args : List String) (file : Option String := none)
    (command : Option Command := none) :
    Except String (Option String × Command) := do
  let opts := match command with
    | some (.run opts) => opts
    | _ => {}
  let conflict := "Use --dump or --tokens alone, without run options"
  let inspecting := match command with
    | some .dump | some .tokens => true
    | _ => false
  match args with
  | [] =>
    return (file, command.getD (.run {}))
  | "--dump" :: rest =>
    if command.isSome then throw conflict
    parseArgs rest file (some .dump)
  | "--tokens" :: rest =>
    if command.isSome then throw conflict
    parseArgs rest file (some .tokens)
  | "--trace" :: rest =>
    if inspecting then throw conflict
    parseArgs rest file (some (.run { opts with trace := true }))
  | "--kraken" :: rest =>
    if inspecting then throw conflict
    parseArgs rest file (some (.run { opts with backend := .kraken }))
  | "--steps" :: arg :: rest =>
    if inspecting then throw conflict
    let some n := arg.toNat? | throw "--steps needs a nonnegative integer"
    parseArgs rest file (some (.run { opts with steps := some n }))
  | ["--steps"] => throw "Missing number after --steps"
  | arg :: rest =>
    if arg != "-" && arg.startsWith "-" then throw s!"Unknown option '{arg}'"
    match file with
    | some _ => throw "Expected only one BASIC file"
    | none => parseArgs rest (some arg) command

/-- File presentation consumes the same display bytes as the terminal.
Only a tagged integer row loses the spaces reserved for its sign and suffix. -/
private def handle (readKey : IO Core.Key) (trace : Bool) (tree : Core.Tree)
    (steps := 0) (integer := false) (diagnostic := false) : IO UInt32 := do
  match tree with
  | .impure .step k =>
    if trace then IO.println s!"step #{steps + 1}"
    handle readKey trace (k ()) (steps + 1) integer diagnostic
  | .impure .checkBreak k => handle readKey trace (k false) steps integer diagnostic
  | .impure (.notice .diagnostic) k =>
    (← IO.getStdout).flush
    handle readKey trace (k ()) steps false true
  | .impure (.notice .integer) k =>
    if trace then IO.print "printInt "
    handle readKey trace (k ()) steps true diagnostic
  | .impure (.writeByte b) k =>
    if b != 13 && !(integer && b == 32) then
      if diagnostic then IO.eprint (Char.ofNat b.toNat)
      else if trace && !integer then IO.println s!"writeByte {b}"
      else IO.print (Char.ofNat b.toNat)
    handle readKey trace (k ()) steps (integer && b != 10) diagnostic
  | .impure .clearScreen k =>
    if trace then IO.println "clearScreen" else IO.print "\x0c"
    handle readKey trace (k ()) steps false diagnostic
  | .impure .readKey k =>
    let key ← readKey
    if trace then IO.println s!"readKey {repr key}"
    handle readKey trace (k key) steps integer diagnostic
  | .pure (.done (.ok ())) =>
    if diagnostic then return 1
    if trace then IO.println "halted"
    return 0
  | .pure (.done (.error fault)) =>
    throw (IO.userError s!"Interpreter fault: {repr fault}")
  | .pure .outOfFuel =>
    if trace then IO.println "outOfFuel"
    else
      (← IO.getStdout).flush
      IO.eprintln s!"Reached the statement limit ({steps}). Use --steps N to change it."
    return 0

private def runFile (file : String) (command : Command) : IO UInt32 := do
  let source ← if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
  let atFile := fun msg : String => s!"{file}: {msg}"
  match command with
  | .tokens =>
    Inspect.tokens file source
    return 0
  | .dump =>
    Inspect.dump file source
    return 0
  | .run ⟨backend, steps, trace⟩ =>
    let rows ← IO.ofExcept ((Core.Batch.read source).mapError atFile)
    let execution := match backend with
      | .lean => Core.Batch.run Spec.batch rows
      | .kraken => Core.Batch.run AArch64.batch rows
    Core.Terminal.withInput fun readKey =>
      handle readKey trace (execution.run (steps.getD defaultSteps))

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  match parseArgs args with
  | .error msg =>
    IO.eprintln msg
    IO.eprintln usage
    return 2
  | .ok (file, command) =>
    try
      match file, command with
      | some name, cmd => runFile name cmd
      | none, .run ⟨.lean, steps, trace⟩ =>
        Core.Terminal.run Spec.Session.cycle Spec.Session.boot steps trace
      | none, .run ⟨.kraken, steps, trace⟩ =>
        Core.Terminal.run AArch64.cycle AArch64.initial steps trace
      | none, .dump | none, .tokens =>
        IO.eprintln "Missing BASIC file"
        return 2
    catch err =>
      IO.eprintln (toString err)
      return 1
