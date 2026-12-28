module

public import GWBasic.AArch64.Interpreter.Code
public import Std.Data.TreeMap

@[expose] public section

namespace GWBasic.AArch64

abbrev Word := BitVec 64

inductive Port where
  | put | clear | tick | accept | close | edit
  | prompt | diagnostic | integer | listing
  deriving Repr, DecidableEq

def Port.label : Port → String
  | .put => "device_put"
  | .clear => "device_clear"
  | .tick => "device_tick"
  | .accept => "device_accept"
  | .close => "device_close"
  | .edit => "device_edit"
  | .prompt => "device_prompt"
  | .diagnostic => "device_diagnostic"
  | .integer => "device_integer"
  | .listing => "device_listing"

def Port.all : List Port :=
  [.put, .clear, .tick, .accept, .close, .edit, .prompt, .diagnostic, .integer, .listing]

def offset (i : Nat) : Int64 := Int64.ofNat (4 * i)
def index (pc : Int64) : Nat := pc.toInt.toNat / 4

def mask (x : Word) : Word := x &&& 65535

namespace Machine

open Kraken.AArch64

/-- Index the quoted instructions once, without changing any operands.
Use ordered string comparisons so the kernel can evaluate label lookups.
Accumulating a reversed list avoids reducing a long chain of array pushes. -/
structure Image where
  code : Array Instr
  labels : Kraken.Labels
  ports : Std.TreeMap Int64 Port

def indexCode (source : Kraken.AArch64.Program) : Except String Image := do
  let mut reversed := []
  let mut count := 0
  let mut names : Std.TreeMap String Int64 := ∅
  for directive in source do
    match directive with
    | .instr i =>
      reversed := i :: reversed
      count := count + 1
    | .label name =>
      if names.contains name then throw s!"Duplicate label {name}"
      names := names.insert name (offset count)
    | _ => throw "Expected an instruction or label in the interpreter"
  let code := reversed.reverse.toArray
  let mut ports := ∅
  for port in Port.all do
    let some pc := names[port.label]? | throw s!"Missing device {port.label}"
    let some ⟨.W64, .RET (.low (.reg .X30) _)⟩ := code[index pc]?
      | throw s!"Expected RET at {port.label}"
    ports := Std.TreeMap.insert ports pc port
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

end Machine
end GWBasic.AArch64
