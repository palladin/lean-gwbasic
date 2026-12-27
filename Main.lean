import GWBasic

open GWBasic

private def defaultSteps := 1000

private inductive Backend where
  | lean
  | kraken

private structure RunOptions where
  backend : Backend := .lean
  steps : Nat := defaultSteps
  trace : Bool := false

private inductive Command where
  | run (options : RunOptions)
  | dump

private def usage := String.intercalate "\n" [
  "lake exe gwbasic [--kraken] [--steps N] [--trace] FILE",
  "lake exe gwbasic --dump FILE",
  "  FILE       Read a numbered BASIC listing from a file or - for stdin.",
  "  --kraken   Execute the AArch64 interpreter through Kraken.",
  s!"  --steps N  Execute at most N statements (default {defaultSteps}).",
  "  --trace    Show step, printInt, and the final outcome.",
  "  --dump     Inspect the AArch64 listing records without running the program.",
  "  --help     Show this help."
]

/-- Keep track of explicit run flags until the whole command is parsed.
Even an explicit default such as `--steps 1000` conflicts with `--dump`. -/
private def parseArgs (args : List String) (file : Option String := none)
    (run : Option RunOptions := none) (dump : Bool := false) :
    Except String (String × Command) := do
  let opts := run.getD {}
  match args with
  | [] =>
    let some name := file | throw "Missing BASIC file"
    match dump, run with
    | false, _ => return (name, .run opts)
    | true, none => return (name, .dump)
    | true, some _ => throw "--dump cannot be combined with --kraken, --trace, or --steps"
  | "--dump" :: rest => parseArgs rest file run true
  | "--trace" :: rest => parseArgs rest file (some { opts with trace := true }) dump
  | "--kraken" :: rest => parseArgs rest file (some { opts with backend := .kraken }) dump
  | "--steps" :: arg :: rest =>
    let some n := arg.toNat? | throw "--steps needs a nonnegative integer"
    parseArgs rest file (some { opts with steps := n }) dump
  | ["--steps"] => throw "Missing number after --steps"
  | arg :: rest =>
    if arg != "-" && arg.startsWith "-" then throw s!"Unknown option '{arg}'"
    match file with
    | some _ => throw "Expected only one BASIC file"
    | none => parseArgs rest (some arg) run dump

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

/-- Consume the interpreter's effect tree. Only PRINT contributes to normal output. -/
private def handle (trace : Bool) (tree : AArch64.ExecutionTree)
    (steps : Nat := 0) : IO UInt32 := do
  match tree with
  | .impure .step k =>
    if trace then IO.println s!"step #{steps + 1}"
    handle trace (k ()) (steps + 1)
  | .impure (.printInt value) k =>
    if trace then IO.println s!"printInt {value}" else IO.println value
    handle trace (k ()) steps
  | .pure (.done (.ok .halted)) =>
    if trace then IO.println "halted"
    return 0
  | .pure (.done (.ok (.undefinedLine target))) =>
    (← IO.getStdout).flush
    IO.eprintln s!"Undefined line {target}"
    return 1
  | .pure (.done (.error fault)) =>
    (← IO.getStdout).flush
    IO.eprintln s!"Kraken fault: {fault}"
    return 1
  | .pure .outOfFuel =>
    if trace then IO.println "outOfFuel"
    else
      (← IO.getStdout).flush
      IO.eprintln s!"Reached the statement limit ({steps}). Use --steps N to change it."
    return 0

private def runFile (file : String) (command : Command) : IO UInt32 := do
  let source ← if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
  match parseListing source with
  | .error msg =>
    IO.eprintln s!"{file}: {msg}"
    return 1
  | .ok listing =>
    match command with
    | .dump =>
      dumpListing listing
      return 0
    | .run ⟨.lean, steps, trace⟩ =>
      handle trace ((Except.ok <$> interpretListing listing).run steps)
    | .run ⟨.kraken, steps, trace⟩ =>
      match AArch64.load listing with
      | .error (.encoding err) => throw (IO.userError (encodingMessage err))
      | .error .addressOverflow => throw (IO.userError "Listing exceeds AArch64 address space")
      | .ok s => handle trace (AArch64.runKraken s steps)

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
    try runFile file command
    catch err =>
      IO.eprintln (toString err)
      return 1
