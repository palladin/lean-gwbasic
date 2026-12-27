import GWBasic.Session.Engine.Run

/-! A file is a sequence of edits followed by RUN. The file device supplies
whole lines instead of keys. Both devices use the same interpreter image. -/

namespace GWBasic.Session.Batch

abbrev Rows := List (List UInt8)

/-- Validate the file envelope only. The interpreter reads the numbers,
scans the text and applies the edits in source order. -/
def read (source : String) : Except String Rows := do
  let text := (source.takeWhile (· != '\x1a')).copy
  let lines := ((text.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n"
  let mut rows := []
  for (raw, i) in lines.zipIdx 1 do
    if raw.utf8ByteSize > capacity then throw s!"Source line {i}: Line buffer overflow"
    let line := (raw.takeWhile (· != '\x00')).copy.replace "\t" " "
    let some c := line.toList.dropWhile (· == ' ') |>.head? | continue
    unless c.isDigit do throw s!"Source line {i}: Direct statement in file"
    unless line.toList.all (fun c => ' ' ≤ c && c ≤ '~') do
      throw s!"Source line {i}: Expected ASCII text"
    rows := line.toUTF8.data.toList :: rows
  return rows.reverse

structure Driver (σ : Type) where
  initial : σ
  submit : σ → List UInt8 → σ
  step : σ → Cycle σ

-- Allow a complete LIST of the workspace within one statement.
def slice := 64 * Engine.slice

def leanWith (gas : Nat) : Driver Engine.State where
  initial := {}
  submit := Engine.submit
  step := Engine.advance (Engine.transition .file Engine.program)
    (fun _ s => s) (fun _ s => s) (fun w => { w with pc := Engine.offset 1 }) gas none

def krakenWith (gas : Nat) : Driver Kraken.AArch64.MachineState where
  initial := Engine.Machine.initial
  submit := Engine.Machine.submit
  step := Engine.advance (Engine.Machine.transition .file Engine.program)
    (fun _ t => t) (fun _ t => t) (fun v => { v with pc := Engine.offset 1 }) gas none

def lean := leanWith slice
def kraken := krakenWith slice

/-- A submitted edit ends at accept. RUN reaches the first statement
boundary or finishes immediately for an empty program. Only the statement
loop consumes fuel. -/
def load (d : Driver σ) : Rows → σ → Execution
  | [], s => resume (loop d.step) (d.step (d.submit s "RUN".toUTF8.data.toList))
  | row :: rest, s => resume (load d rest) (d.step (d.submit s row))

def run (d : Driver σ) (rows : Rows) := load d rows d.initial

end GWBasic.Session.Batch
