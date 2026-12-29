import GWBasic.Core.Execution
import GWBasic.Core.Display

/-! A keyboard and text display for both interactive backends. -/

namespace GWBasic.Core.Terminal

private structure KeyboardIO where
  input : IO.FS.Stream
  terminal : Bool
  previousCR : IO.Ref Bool
  queued : IO.Ref (Std.Queue UInt8)
  lineLength : IO.Ref Nat

/-- The terminal uses VMIN=VTIME=0. Read without blocking at a statement
boundary. Preserve typeahead for the editor. Piped transcripts consume
input only when the editor asks for a key. -/
private def checkBreak (kb : KeyboardIO) : IO Bool := do
  if !kb.terminal then return false
  (← IO.getStdout).flush
  let some b := (← kb.input.read 1)[0]? | return false
  if b == 3 then return true
  kb.queued.modify (·.enqueue b)
  return false

private def pollByte (kb : KeyboardIO) : IO (Option UInt8) := do
  if let some (b, rest) := (← kb.queued.get).dequeue? then
    kb.queued.set rest
    return some b
  return (← kb.input.read 1)[0]?

/-- A shortcut expands at the current position, before any typeahead. -/
private def prepend (kb : KeyboardIO) (bytes : List UInt8) : IO Unit :=
  kb.queued.modify fun q => { q with dList := bytes ++ q.dList }

/-- Track the visible input, including a line supplied by EDIT. Esc then
expands to the same Backspace keys the user would press to erase it. -/
private def updateLength (n : Nat) (b : UInt8) : Nat :=
  if b == 8 then n - 1
  else if b == 13 || b == 10 then 0
  else if b ≥ 32 then n + 1
  else n

private def eraseLine (kb : KeyboardIO) : IO Unit := do
  prepend kb (List.replicate (min capacity (← kb.lineLength.get)) 8)

private def escape (kb : KeyboardIO) : IO Unit := do
  let mut code := ""
  for _ in [:12] do
    let mut next ← pollByte kb
    if next.isNone then
      IO.sleep 15
      next ← pollByte kb
    let some b := next | break
    if code.isEmpty && b != 79 && b != 91 then
      prepend kb [b]
      break
    code := code.push (Char.ofNat b.toNat)
    if code == "O" || code == "[" || code == "[[" then continue
    if 64 ≤ b && b ≤ 126 then break
  if code.isEmpty then return ← eraseLine kb
  let expansion := shortcut code
  if !expansion.isEmpty then prepend kb expansion.toUTF8.data.toList

private def readKey (kb : KeyboardIO) : IO Key := do
  (← IO.getStdout).flush
  repeat
    let some b ← pollByte kb | do
      if !kb.terminal then return .eof
      IO.sleep 8
      continue
    let cr ← kb.previousCR.get
    kb.previousCR.set (b == 13)
    if cr && b == 10 then continue
    if b == 27 then
      if kb.terminal then escape kb else eraseLine kb
      continue
    if let some key := key? b then return key
  return .eof

private def showKey : Key → String
  | .text b _ => reprStr (Char.ofNat b.toNat)
  | .backspace => "Backspace"
  | .enter => "Enter"
  | .eof => "EOF"

/-- stty must inherit the terminal on stdin. -/
private def stty (args : Array String) : IO String := do
  let child ← IO.Process.spawn { cmd := "stty", args, stdin := .inherit, stdout := .piped }
  let output ← child.stdout.readToEnd
  unless (← child.wait) == 0 do throw (IO.userError "Could not configure the terminal")
  return output.trimAscii.copy

private def clearDisplay : IO Unit := do
  let out ← IO.getStdout
  if !(← out.isTty) then
    -- A page break records each clear in redirected text without ANSI styling.
    out.putStr "\x0c"
  else if !(← (← IO.getStdin).isTty) then
    -- Piped keystrokes leave the result on the caller's screen.
    out.putStr "\x1b[2J\x1b[H"
  else
    let size ← stty #["size"]
    let [rows, cols] := (size.splitOn " ").filterMap String.toNat?
      | return ← out.putStr (clearSequence 0 0)
    out.putStr (clearSequence rows cols)

private def handle (kb : KeyboardIO) (trace : Bool) :
    Freer Effect α → IO α
  | .pure result => pure result
  | .impure (.notice _) k => handle kb trace (k ())
  | .impure .step k => do
    if trace then IO.println "step"
    handle kb trace (k ())
  | .impure .checkBreak k => do
    let stop ← checkBreak kb
    if trace then IO.println s!"checkBreak {stop}"
    handle kb trace (k stop)
  | .impure .clearScreen k => do
    kb.lineLength.set 0
    if trace then IO.println "clearScreen" else clearDisplay
    handle kb trace (k ())
  | .impure .readKey k => do
    let key ← readKey kb
    if trace then IO.println s!"readKey {showKey key}"
    handle kb trace (k key)
  | .impure (.writeByte byte) k => do
    kb.lineLength.modify (updateLength · byte)
    if trace then IO.println s!"writeByte {byte}"
    else (← IO.getStdout).write (ByteArray.mk #[byte])
    handle kb trace (k ())

private def finish (trace : Bool) : Result → IO UInt32
  | .ok () => do
    if trace then IO.println "closed"
    return 0
  | .error .instructionLimit => throw (IO.userError "Kraken exceeded the session instruction bound")
  | .error (.cpu msg) => throw (IO.userError s!"Kraken fault: {msg}")

/-- Bounded runs use the fuelled program directly. For a live session, drive
the same transitions one at a time without imposing a total key limit. -/
private def drive (transition : σ → Cycle σ) (initial : σ)
    (steps : Option Nat) (trace : Bool) : IO UInt32 := do
  let input ← IO.getStdin
  let kb : KeyboardIO := ⟨input, ← input.isTty, ← IO.mkRef false, ← IO.mkRef ∅, ← IO.mkRef 0⟩
  if let some fuel := steps then
    match ← handle kb trace ((loop transition initial).run fuel) with
    | .done result => return ← finish trace result
    | .outOfFuel =>
      if trace then IO.println "outOfFuel"
      else IO.eprintln s!"Reached the session limit ({fuel})."
      return 0
  let mut state := initial
  repeat
    match ← handle kb trace (tick transition state) with
    | .next next => state := next
    | .done result => return ← finish trace result
  return 0

private def withKeyboard (trace : Bool) (action : IO UInt32) : IO UInt32 := do
  unless ← (← IO.getStdin).isTty do return ← action
  let saved ← stty #["-g"]
  try
    let flags := #["-icanon", "-echo", "-isig", "-icrnl", "-ixon", "min", "0", "time", "0"]
    discard <| stty (if trace then flags else flags.push "-onlcr")
    action
  finally
    discard <| stty #[saved]

/-- File programs can enter the same line editor through INPUT. -/
def withInput (action : IO Key → IO UInt32) : IO UInt32 := do
  let input ← IO.getStdin
  let kb : KeyboardIO := ⟨input, ← input.isTty, ← IO.mkRef false, ← IO.mkRef ∅, ← IO.mkRef 0⟩
  let saved ← IO.mkRef (none : Option String)
  let restore := do
    if let some flags ← saved.get then
      discard <| stty #[flags]
      saved.set none
  let next := do
    if kb.terminal && (← saved.get).isNone then
      saved.set (some (← stty #["-g"]))
      discard <| stty #["-icanon", "-echo", "-isig", "-icrnl", "-ixon", "min", "0", "time", "0"]
    let key ← readKey kb
    if key == .enter || key == .eof then restore
    return key
  try action next finally restore

def run (transition : σ → Cycle σ) (initial : σ) (steps : Option Nat)
    (trace : Bool) : IO UInt32 := do
  let out ← IO.getStdout
  let fullScreen := !trace && (← out.isTty) && (← (← IO.getStdin).isTty)
  try
    if fullScreen then out.putStr "\x1b[?1049h\x1b[3 q"
    withKeyboard trace (drive transition initial steps trace)
  finally
    if fullScreen then
      out.putStr "\x1b[0m\x1b[r\x1b[0 q\x1b[?25h\x1b[?1049l"
    out.flush

end GWBasic.Core.Terminal
