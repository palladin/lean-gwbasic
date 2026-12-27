import GWBasic
import GWBasic.Session.Terminal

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
  s!"  --steps N  Limit session cycles or file statements (file default {defaultSteps}).",
  "  --trace    Show interpreter events.",
  "  --dump     Inspect the reference model’s 24-byte records (integer subset).",
  "  --tokens   Inspect the reference tokenizer and source columns.",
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

private def encodingMessage : AArch64.EncodingError → String
  | .lineOutOfRange n => s!"Line number {n} exceeds the unsigned 64-bit range"
  | .targetOutOfRange n t => s!"Line {n}: GOTO target {t} exceeds the unsigned 64-bit range"
  | .valueOutOfRange n v => s!"Line {n}: integer literal {v} is outside the signed 64-bit range"

private def showExpr : Expr → String
  | .literal value => toString value
  | .variable v => v.name

private def showStatement : Statement → String
  | .assign dest expr => s!"LET {dest.name} = {showExpr expr}"
  | .print expr => s!"PRINT {showExpr expr}"
  | .goto target => s!"GOTO {target}"
  | .endProgram => "END"
  | .skip => "<skip>"
  | .invalid err => s!"<error {err.code}: {err}>"

private def showToken : Token → String
  | .keyword word => word
  | .name stem sigil =>
    let name := match sigil with
      | some s => stem.push s.char
      | none => stem
    s!"name({name})"
  | .decimal n => s!"decimal({n})"
  | .hex n => s!"hex({n})"
  | .octal n => s!"octal({n})"
  | .target n => s!"line({n})"
  | .symbol c => String.singleton c
  | .quoted s => reprStr s
  | .comment s => s!"REM({reprStr s})"
  | .data s => s!"DATA({reprStr s})"

private def showTokens (lines : List SourceLine) : IO Unit := do
  for line in lines do
    let tokens := line.tokens.map fun t => s!"@{t.column} {showToken t.token}"
    IO.println s!"{line.number}    {String.intercalate "  " tokens}"

/-- Display the words read back from the byte image at the loader's base address. -/
private def dumpListing (listing : Listing) : IO Unit := do
  let image ← match AArch64.encode listing with
    | .ok image => pure image
    | .error err => throw (IO.userError (encodingMessage err))
  let some records := AArch64.unpack? image | throw (IO.userError "Incomplete listing record")
  IO.println s!"{image.size} bytes ({records.length} × {AArch64.Record.byteSize}), little-endian"
  IO.println "Address     Line                Opcode              Operand             BASIC"
  for (r, i) in records.zipIdx do
    let some (line, stmt) := r.toLine? | throw (IO.userError "Invalid listing record")
    let address := "0x" ++ String.ofList
      (Nat.toDigits 16 (AArch64.listingBase.toNat + i * AArch64.Record.byteSize))
    let padding := String.ofList (List.replicate (11 - address.length) ' ')
    let words := s!"0x{r.line.toHex}  0x{r.opcode.toHex}  0x{r.operand.toHex}"
    IO.println s!"{address}{padding} {words}  {line} {showStatement stmt}"

/-- File presentation consumes the same display bytes as the terminal.
Only a tagged integer row loses the spaces reserved for its sign and suffix. -/
private def handle (trace : Bool) (tree : Session.Tree)
    (steps := 0) (integer := false) (diagnostic := false) : IO UInt32 := do
  match tree with
  | .impure .step k =>
    if trace then IO.println s!"step #{steps + 1}"
    handle trace (k ()) (steps + 1) integer diagnostic
  | .impure .checkBreak k => handle trace (k false) steps integer diagnostic
  | .impure (.notice .diagnostic) k =>
    (← IO.getStdout).flush
    handle trace (k ()) steps false true
  | .impure (.notice .integer) k =>
    if trace then IO.print "printInt "
    handle trace (k ()) steps true diagnostic
  | .impure (.writeByte b) k =>
    if b != 13 && !(integer && b == 32) then
      if diagnostic then IO.eprint (Char.ofNat b.toNat)
      else if trace && !integer then IO.println s!"writeByte {b}"
      else IO.print (Char.ofNat b.toNat)
    handle trace (k ()) steps (integer && b != 10) diagnostic
  | .impure .clearScreen k =>
    if trace then IO.println "clearScreen" else IO.print "\x0c"
    handle trace (k ()) steps false diagnostic
  | .impure .readKey _ => throw (IO.userError "Unexpected keyboard request in file mode")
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
    showTokens (← IO.ofExcept ((tokenizeListing source).mapError atFile))
    return 0
  | .dump =>
    dumpListing (← IO.ofExcept ((parseListing source).mapError atFile))
    return 0
  | .run ⟨backend, steps, trace⟩ =>
    let rows ← IO.ofExcept ((Session.Batch.read source).mapError atFile)
    let execution := match backend with
      | .lean => Session.Batch.run Session.Batch.lean rows
      | .kraken => Session.Batch.run Session.Batch.kraken rows
    handle trace (execution.run (steps.getD defaultSteps))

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
        Session.Terminal.run Session.cycle Session.boot steps trace
      | none, .run ⟨.kraken, steps, trace⟩ =>
        Session.Terminal.run Session.AArch64.cycle Session.AArch64.initial steps trace
      | none, .dump | none, .tokens =>
        IO.eprintln "Missing BASIC file"
        return 2
    catch err =>
      IO.eprintln (toString err)
      return 1
