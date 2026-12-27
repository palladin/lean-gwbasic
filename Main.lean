import GWBasic

open GWBasic

private structure Options where
  steps : Option Nat := none
  trace : Bool := false
  kraken : Bool := false
  dump : Bool := false

private def defaultSteps := 1000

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

private def parseArgs (args : List String) (opts : Options := {}) (file : Option String := none) :
    Except String (String × Options) := do
  match args with
  | [] =>
    let some name := file | throw "Missing BASIC file"
    if opts.dump && (opts.trace || opts.steps.isSome || opts.kraken) then
      throw "--dump cannot be combined with --kraken, --trace, or --steps"
    return (name, opts)
  | "--dump" :: rest => parseArgs rest { opts with dump := true } file
  | "--trace" :: rest => parseArgs rest { opts with trace := true } file
  | "--kraken" :: rest => parseArgs rest { opts with kraken := true } file
  | "--steps" :: arg :: rest =>
    let some n := arg.toNat? | throw "--steps needs a nonnegative integer"
    parseArgs rest { opts with steps := some n } file
  | ["--steps"] => throw "Missing number after --steps"
  | arg :: rest =>
    if arg != "-" && arg.startsWith "-" then throw s!"Unknown option '{arg}'"
    if file.isSome then throw "Expected only one BASIC file"
    parseArgs rest opts (some arg)

private def encodingMessage : AArch64.EncodingError → String
  | .lineOutOfRange n => s!"Line number {n} exceeds the unsigned 64-bit range"
  | .targetOutOfRange n t => s!"Line {n}: GOTO target {t} exceeds the unsigned 64-bit range"
  | .valueOutOfRange n v => s!"Line {n}: PRINT value {v} is outside the signed 64-bit range"

private def showStatement : Statement → String
  | .print value => s!"PRINT {value}"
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
private def handle (trace : Bool) (tree : Freer BasicEffect (RunResult (Except String Outcome)))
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
  | .pure (.done (.error msg)) =>
    (← IO.getStdout).flush
    IO.eprintln s!"Kraken fault: {msg}"
    return 1
  | .pure .outOfFuel =>
    if trace then IO.println "outOfFuel"
    else
      (← IO.getStdout).flush
      IO.eprintln s!"Reached the statement limit ({steps}). Use --steps N to change it."
    return 0

private def runFile (file : String) (opts : Options) : IO UInt32 := do
  let source ← if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
  match parseListing source with
  | .error msg =>
    IO.eprintln s!"{file}: {msg}"
    return 1
  | .ok listing =>
    if opts.dump then
      dumpListing listing
      return 0
    let steps := opts.steps.getD defaultSteps
    if opts.kraken then
      match AArch64.load listing with
      | .error (.encoding err) => throw (IO.userError (encodingMessage err))
      | .error .addressOverflow => throw (IO.userError "Listing exceeds AArch64 address space")
      | .ok s => handle opts.trace (AArch64.runKraken s steps)
    else
      handle opts.trace ((Except.ok <$> interpretListing listing).run steps)

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  match parseArgs args with
  | .error msg =>
    IO.eprintln msg
    IO.eprintln usage
    return 2
  | .ok (file, opts) =>
    try runFile file opts
    catch err =>
      IO.eprintln (toString err)
      return 1
