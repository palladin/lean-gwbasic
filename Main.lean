import App
import GWBasic.Spec
import GWBasic.AArch64.Console

open GWBasic

private def defaultSteps := 20000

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
  "  No FILE    Start a text session. Use PRINT, CLS, numbered lines, EDIT, LIST, LOAD, SAVE, RUN, NEW.",
  "             Ctrl-C interrupts RUN. SYSTEM or Ctrl-D exits at the prompt.",
  "  FILE       Run ASCII or unprotected tokenized BASIC. Use - for stdin.",
  "  --kraken   Execute the AArch64 interpreter through Kraken.",
  s!"  --steps N  Limit cycles. Redirected file runs default to {defaultSteps}.",
  "  --trace    Show interpreter events.",
  "  --dump     Show the packed bytes of each stored line.",
  "  --tokens   Show the stored tokens of each line.",
  "  --help     Show this help."
]

/-- Keep track of explicit run flags until the whole command is parsed.
Even an explicit limit such as `--steps 1000` conflicts with `--dump`. -/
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

private structure Display where
  steps : Nat := 0
  integer : Bool := false
  diagnostic : Bool := false

/-- File presentation consumes the same display bytes as the terminal.
Only a tagged integer row loses the spaces reserved for its sign and suffix. -/
private def handle (readKey : IO Core.Key) (pollKey : IO Core.Poll) (trace : Bool) (tree : Freer Core.Effect α)
    (display : Display) : IO (α × Display) := do
  let ⟨steps, integer, diagnostic⟩ := display
  match tree with
  | .impure .step k =>
    if trace then IO.println s!"step #{steps + 1}"
    handle readKey pollKey trace (k ()) {display with steps := steps + 1}
  | .impure .checkBreak k => handle readKey pollKey trace (k false) display
  | .impure (.notice .diagnostic) k =>
    (← IO.getStdout).flush
    handle readKey pollKey trace (k ()) {display with integer := false, diagnostic := true}
  | .impure (.notice .integer) k =>
    if trace then IO.print "printInt "
    handle readKey pollKey trace (k ()) {display with integer := true}
  | .impure (.writeByte b) k =>
    if b != 13 && !(integer && b == 32) then
      if diagnostic then IO.eprint (Char.ofNat b.toNat)
      else if trace && !integer then IO.println s!"writeByte {b}"
      else (← IO.getStdout).write (ByteArray.mk #[b])
    handle readKey pollKey trace (k ()) {display with integer := integer && b != 10}
  | .impure .clearScreen k =>
    if trace then IO.println "clearScreen" else IO.print "\x0c"
    handle readKey pollKey trace (k ()) {display with integer := false}
  | .impure .pollKey k =>
    let key ← pollKey
    if trace then IO.println s!"pollKey {repr key}"
    handle readKey pollKey trace (k key) display
  | .impure (.loadText _) _ | .impure (.saveText _ _) _ =>
    throw (IO.userError "File commands require the interactive prompt")
  | .impure .readKey k =>
    let key ← readKey
    if trace then IO.println s!"readKey {repr key}"
    handle readKey pollKey trace (k key) display
  | .pure result => return (result, display)

private def finish (trace : Bool) (outcome : RunResult Core.Result) (display : Display) : IO UInt32 := do
  match outcome with
  | .done (.ok ()) =>
    if display.diagnostic then return 1
    if trace then IO.println "halted"
    return 0
  | .done (.error fault) =>
    throw (IO.userError s!"Interpreter fault: {repr fault}")
  | .outOfFuel =>
    if trace then IO.println "outOfFuel"
    else
      (← IO.getStdout).flush
      IO.eprintln s!"Reached the statement limit ({display.steps}). Use --steps N to change it."
    return 0

/-- A live terminal can spend an arbitrary number of cycles waiting for
a key. Drive the same file transitions without a total statement limit. -/
private def runListing (driver : Core.Batch.Driver σ) (rows : Core.Batch.Rows)
    (steps : Option Nat) (trace : Bool) : IO UInt32 := do
  let interactive ← (← IO.getStdin).isTty
  Core.Terminal.withInput fun readKey pollKey => do
    if steps.isSome || !interactive then
      let tree := (Core.Batch.run driver rows).run (steps.getD defaultSteps)
      let (outcome, display) ← handle readKey pollKey trace tree {}
      return ← finish trace outcome display
    let mut state := driver.initial
    let mut display : Display := {}
    for row in rows ++ ["RUN".toUTF8.data.toList] do
      let (reply, next) ← handle readKey pollKey trace (driver.step (driver.submit state row)) display
      display := next
      match reply with
      | .next s => state := s
      | .done r => return ← finish trace (.done r) display
    repeat
      let (reply, next) ← handle readKey pollKey trace (Core.tick driver.step state) display
      display := next
      match reply with
      | .next s => state := s
      | .done r => return ← finish trace (.done r) display
    return 0

private def runFile (file : String) (command : Command) : IO UInt32 := do
  let atFile := fun msg : String => s!"{file}: {msg}"
  let bytes ← if file == "-" then (← IO.getStdin).readBinToEnd else IO.FS.readBinFile file
  let source ← IO.ofExcept ((Spec.Disk.read bytes).mapError atFile)
  match command with
  | .tokens =>
    Inspect.tokens file source
    return 0
  | .dump =>
    Inspect.dump file source
    return 0
  | .run ⟨backend, steps, trace⟩ =>
    let rows ← IO.ofExcept ((Core.Batch.read source).mapError atFile)
    match backend with
    | .lean => runListing Spec.Session.fileDriver rows steps trace
    | .kraken => runListing AArch64.Console.batch rows steps trace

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
        Core.Terminal.run (Spec.Session.transition .terminal) {} steps trace
      | none, .run ⟨.kraken, steps, trace⟩ =>
        Core.Terminal.run (AArch64.Console.cycle .terminal AArch64.Console.statementSlice) AArch64.Console.initial steps trace
      | none, .dump | none, .tokens =>
        IO.eprintln "Missing BASIC file"
        return 2
    catch err =>
      IO.eprintln (toString err)
      return 1
