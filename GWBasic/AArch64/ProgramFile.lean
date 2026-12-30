import GWBasic.AArch64.Keyboard.Files
import GWBasic.AArch64.Batch
import GWBasic.Core.ProgramFile

namespace GWBasic.AArch64.ProgramFile

open Core
open Kraken.AArch64 (MachineState)

/-- The parser returns to address zero. All other PCs belong to the
quotation, including its RET. -/
def execute : Nat → MachineState → Except Fault MachineState
  | 0, _ => .error .instructionLimit
  | n+1, s =>
    if s.pc == 0 then .ok s else
    match (Kraken.AArch64.Executable.step Keyboard.Files.executable s .done).run 0 with
    | .error msg => .error (.cpu msg)
    | .ok t => execute n t

def parse (line : List UInt8) : Except Fault Core.ProgramFile.Command := do
  let s ← execute (9 * line.length + 80) {
    pc := Keyboard.Files.executable.startAddr
    data.dmem := Mem.storeBytes ∅ 0 (line ++ [0]) }
  let r := s.data.regs
  let bytes := (line.drop r.X1.toNat).take (r.X2.toNat - r.X1.toNat)
  let name := String.ofList (bytes.map (Char.ofNat ·.toNat))
  match r.X0.toNat with
  | 0 => return .ordinary
  | 1 => return .load name
  | 2 => return .save name
  | 3 => return .missing
  | 4 => return .badName
  | 5 => return .syntax
  | _ => throw (.cpu "Invalid file command")

/-- Drive the same quoted BASIC code as an ordinary prompt command.
An internal LIST answers its own break polls and resumes one row at a time. -/
abbrev Drive := Capture → MachineState → Cycle State

def capture (rev : List UInt8) : Cycle State → Except Fault (List UInt8 × State)
  | .impure (.writeByte b) k => capture (b :: rev) (k ())
  | .impure .checkBreak k => capture rev (k false)
  | .pure (.next s) => .ok (rev, s)
  | .pure (.done (.error e)) => .error e
  | _ => .error .instructionLimit

/-- At the final prompt the last four bytes are "Ok\r\n". Keep the
listing in reverse order until then so that appending a byte costs O(1). -/
def collect (drive : Drive) : Nat → List UInt8 → Cycle State → Except Fault String
  | 0, _, _ => .error .instructionLimit
  | fuel + 1, rev, run =>
    match capture rev run with
    | .error e => .error e
    | .ok (bs, .running cap m) => collect drive fuel bs (drive cap m)
    | .ok (10 :: 13 :: 107 :: 79 :: bs, .input ..) =>
      match String.fromUTF8? ⟨bs.reverse.toArray⟩ with
      | some text => .ok text
      | none => .error (.cpu "Invalid LIST output")
    | _ => .error (.cpu "Missing LIST prompt")

/-- Each row consumes at least one byte of program space. Allow one
extra cycle for the initial LIST request, including the empty program. -/
def listing (drive : Drive) (m : MachineState) : Except Fault String :=
  collect drive (programCapacity.toNat + 1) [] (drive none (Machine.submit m "LIST".toUTF8.data.toList))

/-- A successful numbered edit returns without an Ok prompt. On error
the last two lines are the diagnostic and Ok. Earlier literal overflow
warnings belong to the scanner and are suppressed during LOAD. NEW
produces just Ok. -/
def edited (run : Cycle State) : Except (Fault ⊕ List UInt8) MachineState :=
  match capture [] run with
  | .error e => .error (.inl e)
  | .ok (10 :: 13 :: 107 :: 79 :: 10 :: 13 :: bs, .input ..) =>
    .error (.inr ((bs.takeWhile (· != 10)).reverse ++ "\r\nOk\r\n".toUTF8.data.toList))
  | .ok (_, .input _ w) => .ok w
  | _ => .error (.inl .instructionLimit)

def load (drive : Drive) (work : MachineState) (lines : Batch.Rows) : Cycle State :=
  let build := do
    let fresh ← edited (drive none (Machine.submit work "NEW".toUTF8.data.toList))
    lines.foldlM (fun w row => edited (drive none (Machine.submit w row))) fresh
  match build with
  | .ok w => Core.ProgramFile.prompt (accept [] w)
  | .error (.inl e) => .pure (.done (.error e))
  | .error (.inr bytes) => output bytes (.pure (.next (accept [] work)))

def run (drive : Drive) (work : MachineState) (line : List UInt8)
    (ordinary : Unit → Cycle State) : Cycle State :=
  match parse line with
  | .error e => .pure (.done (.error e))
  | .ok cmd =>
    Core.ProgramFile.run (accept [] work) (load drive work)
      (fun _ => listing drive work) ordinary cmd

end GWBasic.AArch64.ProgramFile
