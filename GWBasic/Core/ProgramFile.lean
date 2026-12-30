import GWBasic.Core.Batch

/-! File commands at the interactive prompt. LOAD replaces the workspace
only after every numbered edit succeeds. SAVE serializes the same rows
as LIST. Files never supply commands or answers to the keyboard. -/

namespace GWBasic.Core.ProgramFile

inductive Command where
  | ordinary
  | load (name : String)
  | save (name : String)
  | missing
  | badName
  | syntax
  deriving Repr, DecidableEq

/-- Only the last path component determines the default extension. -/
def path (name : String) : String :=
  let leaf := (name.splitOn "/").getLast?.getD ""
  if leaf.isEmpty || leaf.contains '.' then name else name ++ ".BAS"

def prompt (s : σ) (message : String := "") : Cycle σ :=
  output (message ++ "Ok\r\n").toUTF8.data.toList (.pure (.next s))

def error (s : σ) (message : String) := prompt s (message ++ "\r\n")

/-- The device receives only printable, numbered records. Text loading
rejects binary data even when the first embedded NUL follows a line number. -/
def rows (text : String) : Except String Batch.Rows := do
  let source := (text.takeWhile (· != '\x1a')).copy
  unless source.toList.all (fun c =>
      c == '\t' || c == '\r' || c == '\n' || (' ' ≤ c && c ≤ '~')) do
    throw "Bad file mode"
  match Batch.read source with
  | .ok lines => return lines
  | .error msg =>
    if msg.endsWith "Line buffer overflow" then throw "Line buffer overflow"
    if msg.endsWith "Direct statement in file" then throw "Direct statement in file"
    throw "Bad file mode"

/-- The caller supplies its own editor and listing implementation.
A failed transaction returns to the original prompt, including variables. -/
def run (current : σ) (load : Batch.Rows → Cycle σ) (listing : Unit → Except Fault String)
    (ordinary : Unit → Cycle σ) : Command → Cycle σ
  | .ordinary => ordinary ()
  | .missing => error current "Missing operand"
  | .badName => error current "Bad file number"
  | .syntax => error current "Syntax error"
  | .load name => .impure (.loadText (path name)) fun
    | .missing => error current "File not found"
    | .failed => error current "Disk I/O error"
    | .invalid => error current "Bad file mode"
    | .text text =>
      match rows text with
      | .error message => error current message
      | .ok lines => load lines
  | .save name =>
    match listing () with
    | .error fault => .pure (.done (.error fault))
    | .ok text =>
      if (text.splitOn "\r\n").any (·.utf8ByteSize > capacity) then
        error current "Line buffer overflow"
      else .impure (.saveText (path name) text) fun ok =>
        if ok then prompt current else error current "Disk I/O error"

end GWBasic.Core.ProgramFile
