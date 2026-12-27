module

public import GWBasic.Session.Engine.Flow
public import Kraken.AArch64.Semantics

@[expose] public section

/-! Lower the fixed command interpreter to AArch64. The instruction
array is indexed directly so running a loop never scans an assembly
listing. Kraken interprets the instructions, including all branches,
loads, stores and device calls. X29 is reserved for byte addressing. -/

namespace GWBasic.Session.Engine.Machine

open Kraken.AArch64

def reg : Var → XReg
  | .out => .X0
  | .ch => .X1
  | .src => .X2
  | .dst => .X3
  | .cursor => .X4
  | .number => .X5
  | .size => .X6
  | .first => .X7
  | .last => .X8
  | .current => .X9
  | .ptr => .X10
  | .limit => .X11
  | .line => .X12
  | .column => .X13
  | .start => .X14
  | .finish => .X15
  | .acc => .X16
  | .value => .X17
  | .width => .X18
  | .aux => .X19
  | .tmp => .X20
  | .divisor => .X21
  | .digit => .X22
  | .sign => .X23
  | .flag => .X24
  | .radix => .X25
  | .imm => .X26
  | .saved => .X27
  | .link => .X28
  | .lr => .X30

def cond : Test → CondCode
  | .eq => .EQ
  | .ne => .NE
  | .lt => .CC
  | .ge => .CS

abbrev Block := Instr × Instr
abbrev Image := Array Block

def wide (op : Operation .W64) : Instr := ⟨.W64, op⟩
def narrow (op : Operation .W32) : Instr := ⟨.W32, op⟩
def zero : RegOrZr .W64 := .low .XZR .W64
def rhs (v : Var) : ShiftRegExpr .W64 := ⟨reg v, 0, .LSL⟩
def cell : AddrExpr := ⟨XReg.X29, 0⟩
def addressOf (v : Var) := wide (.AND_i XReg.X29 (reg v) 65535)
def nop := wide .NOP

/-- An absolute label expression. A bare integer in a Kraken branch
operand would instead be a PC-relative displacement. -/
def absolute (a : Int64) := ConstExpr.add (.int64 a) 0

def lower : Op → Block
  | .set r v => (nop, wide (.MOVZ (reg r) (.int64 (Int64.ofNat v.toNat)) .LSL0))
  | .copy r a => (nop, wide (.ADD_s (reg r) zero (rhs a)))
  | .add r a b => (nop, wide (.ADD_s (reg r) (reg a) (rhs b)))
  | .sub r a b => (nop, wide (.SUB_s (reg r) (reg a) (rhs b)))
  | .mul r a b => (nop, wide (.MADD (reg r) (reg a) (reg b) zero))
  | .div r a b => (nop, wide (.UDIV (reg r) (reg a) (reg b)))
  | .load r a => (addressOf a, narrow (.LDRB (reg r) cell))
  | .store r a => (addressOf a, narrow (.STRB (reg r) cell))
  | .branch t a b dest =>
    (wide (.SUBS_s zero (reg a) (rhs b)), wide (.B_cond (cond t) (absolute dest)))
  | .jump dest => (nop, wide (.B (absolute dest)))
  | .call dest => (nop, wide (.BL (absolute dest)))
  | .ret r => (nop, wide (.RET (reg r)))

def assemble (code : Graph) : Image := code.map lower

local instance : Kraken.Labels := ⟨fun _ => none⟩

/-- One fetched instruction at the actual PC with four-byte fallthrough. -/
def cpu (s : MachineState) (i : Instr) : Except String MachineState :=
  let next := s.pc + 4
  (i.interp s.data ⟨s.pc, next⟩ (fun d => .done ⟨d, next⟩)
    (fun addr d => .done ⟨d, addr⟩)).run 0

def execute (s : MachineState) (block : Block) : Except String MachineState := do
  let t ← cpu s block.1
  cpu t block.2

def step (code : Image) (s : MachineState) : Except String MachineState := do
  let some block := code[index s.pc]? | throw "Invalid interpreter PC"
  execute s block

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
