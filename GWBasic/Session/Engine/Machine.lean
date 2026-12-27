module

public import GWBasic.Session.Engine.State
public import GWBasic.Session.AArch64.Command.Code

@[expose] public section

namespace GWBasic.Session.Engine.Machine

open Kraken.AArch64

/-- Index the quoted instructions once, without changing any operands.
Kraken resolves branch labels in the original instructions at execution. -/
structure Image where
  code : Array Instr
  labels : Kraken.Labels
  ports : Std.HashMap Int64 Port

def indexCode (source : Kraken.AArch64.Program) : Except String Image := do
  let mut code := #[]
  let mut names : Std.HashMap String Int64 := ∅
  for directive in source do
    match directive with
    | .instr i => code := code.push i
    | .label name =>
      if names.contains name then throw s!"Duplicate label {name}"
      names := names.insert name (offset code.size)
    | _ => throw "Expected an instruction or label in the interpreter"
  let mut ports := ∅
  for port in Port.all do
    let some pc := names[port.label]? | throw s!"Missing device {port.label}"
    let some ⟨.W64, .RET (.low (.reg .X30) _)⟩ := code[index pc]?
      | throw s!"Expected RET at {port.label}"
    ports := Std.HashMap.insert ports pc port
  unless names["Lsubmit"]? == some 0 && names["Linterrupt"]? == some (offset 1) do
    throw "Invalid interpreter entry points"
  return ⟨code, ⟨fun name => names[name]?⟩, ports⟩

/-- One fetched instruction at the actual PC with four-byte fallthrough. -/
def cpu (labels : Kraken.Labels) (s : MachineState) (i : Instr) : Except String MachineState :=
  letI := labels
  let next := s.pc + 4
  (i.interp s.data ⟨s.pc, next⟩ (fun d => .done ⟨d, next⟩)
    (fun addr d => .done ⟨d, addr⟩)).run 0

def step (image : Image) (s : MachineState) : Except String MachineState := do
  let some i := image.code[index s.pc]? | throw "Invalid interpreter PC"
  cpu image.labels s i

def initial : MachineState := {
  pc := 0
  data.dmem := Mem.storeBytes ∅ 0 (List.replicate 65536 0)
}

def transfer (d : MachineData) (a : Word) (b : UInt8) : MachineData :=
  { d with dmem := Mem.storeBytes d.dmem (mask a) [b] }

/-- Pass the raw bytes from the line editor into the command workspace. -/
def submit (s : MachineState) (line : List UInt8) : MachineState :=
  ⟨(line ++ [0]).zipIdx.foldl (fun d (b, i) => transfer d (.ofNat 64 i) b) s.data, 0⟩

end GWBasic.Session.Engine.Machine
