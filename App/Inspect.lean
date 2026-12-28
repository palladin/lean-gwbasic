import Reference.Language.Parser
import Reference.AArch64.Machine

/-! Inspection commands for the earlier integer-only reference model. -/

namespace GWBasic.Reference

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

def tokens (file source : String) : IO Unit := do
  showTokens (← IO.ofExcept ((tokenizeListing source).mapError fun msg => s!"{file}: {msg}"))

def dump (file source : String) : IO Unit := do
  dumpListing (← IO.ofExcept ((parseListing source).mapError fun msg => s!"{file}: {msg}"))

end GWBasic.Reference
