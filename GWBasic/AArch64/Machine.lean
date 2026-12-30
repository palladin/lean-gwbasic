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

/-- Index the quotation without changing any operands. -/
structure Image where
  code : Array Instr
  labels : Kraken.Labels
  ports : Std.TreeMap Int64 Port

/-- A leading one followed by the UTF-8 bytes in base 256. Comparing
these keys avoids repeatedly decoding strings during kernel reduction. -/
def labelKey (s : String) : Nat :=
  s.toUTF8.data.toList.foldl (fun n b => n * 256 + b.toNat) 1

def finishIndex (names : Std.TreeMap Nat Int64) (reversed : List Instr) :
    Except String Image := do
  let code := reversed.reverse.toArray
  let mut ports := ∅
  for port in Port.all do
    let some pc := names[labelKey port.label]? | throw s!"Missing device {port.label}"
    let some ⟨.W64, .RET (.low (.reg .X30) _)⟩ := code[index pc]?
      | throw s!"Expected RET at {port.label}"
    ports := Std.TreeMap.insert ports pc port
  unless names[labelKey "Lsubmit"]? == some 0 &&
      names[labelKey "Linterrupt"]? == some (offset 1) do
    throw "Invalid interpreter entry points"
  return ⟨code, ⟨fun name => names[labelKey name]?⟩, ports⟩

/-- A tail-recursive pass keeps the count and reversed code separate
from the label map during evaluation of the loading proof. -/
def indexAll : Kraken.AArch64.Program → Std.TreeMap Nat Int64 →
    Nat → List Instr → Except String Image
  | [], names, _, reversed => finishIndex names reversed
  | .instr i :: rest, names, n, reversed => indexAll rest names (n+1) (i :: reversed)
  | .label name :: rest, names, n, reversed =>
    let key := labelKey name
    if names.contains key then .error s!"Duplicate label {name}"
    else indexAll rest (names.insert key (offset n)) n reversed
  | _ :: _, _, _, _ => .error "Expected an instruction or label in the interpreter"

def indexCode (source : Kraken.AArch64.Program) : Except String Image :=
  indexAll source ∅ 0 []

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
