module

public import Std.Data.ExtHashMap

@[expose] public section

/-!
The fixed GW-BASIC interpreter is a control-flow graph. Its variables are
words, and its workspace is a 64 KiB array of bytes. BASIC source is always
data. The graph is built once, before the first keystroke.
-/

namespace GWBasic.Session.Engine

abbrev Word := BitVec 64

/-- Named variables shared by the interpreter routines. -/
inductive Var where
  | out | ch | src | dst | cursor | number | size | first | last | current
  | ptr | limit | line | column | start | finish | acc | value | width | aux
  | tmp | divisor | digit | sign | flag | radix | imm | saved | link | lr
  deriving Repr, DecidableEq, Hashable

inductive Test where
  | eq | ne | lt | ge
  deriving Repr, DecidableEq

def Test.holds (t : Test) (x y : Word) : Bool :=
  match t with
  | .eq => x == y
  | .ne => x != y
  | .lt => decide (x < y)
  | .ge => decide (y ≤ x)

inductive Port where
  | put | clear | tick | accept | close | edit
  deriving Repr, DecidableEq

def Port.address : Port → Int64
  | .put => -4
  | .clear => -8
  | .tick => -12
  | .accept => -16
  | .close => -20
  | .edit => -24

def port? (pc : Int64) : Option Port :=
  if pc ≥ 0 then none
  else [Port.put, .clear, .tick, .accept, .close, .edit].find? (·.address == pc)

theorem Port.decode_address (p : Port) : port? p.address = some p := by
  cases p <;> decide

inductive Op where
  | set (d : Var) (value : UInt16)
  | copy (d a : Var)
  | add (d lhs rhs : Var)
  | sub (d lhs rhs : Var)
  | mul (d lhs rhs : Var)
  | div (d lhs rhs : Var)
  | load (d addr : Var)
  | store (r addr : Var)
  | branch (test : Test) (lhs rhs : Var) (target : Int64)
  | jump (target : Int64)
  | call (target : Int64)
  | ret (reg : Var)
  deriving Repr, DecidableEq

abbrev Graph := Array Op

/-- Two instructions per block, even for simple assignments. -/
def offset (i : Nat) : Int64 := Int64.ofNat (8 * i)
def index (pc : Int64) : Nat := pc.toInt.toNat / 8

def mask (x : Word) : Word := x &&& 65535
def byte (x : Word) : UInt8 := (UInt64.ofBitVec x).toUInt8
def widen (x : UInt8) : Word := x.toUInt64.toBitVec

/-- A sparse logical memory. Unwritten bytes are zero. -/
abbrev Memory := Std.ExtHashMap Word UInt8

structure State where
  pc : Int64 := 0
  vars : Std.ExtHashMap Var Word := ∅
  mem : Memory := ∅

def State.get (s : State) (r : Var) : Word := s.vars[r]?.getD 0
def State.read (s : State) (a : Word) : UInt8 := s.mem[mask a]?.getD 0
def State.put (s : State) (r : Var) (v : Word) : State :=
  { s with vars := s.vars.insert r v }
def State.write (s : State) (a : Word) (v : UInt8) : State :=
  { s with mem := s.mem.insert (mask a) v }

/-- Pure word and byte semantics, independent of the processor and its flags. -/
def eval (s : State) (op : Op) : State :=
  let next := { s with pc := s.pc + 8 }
  match op with
  | .set r v => next.put r v.toUInt64.toBitVec
  | .copy r a => next.put r (s.get a)
  | .add r a b => next.put r (s.get a + s.get b)
  | .sub r a b => next.put r (s.get a - s.get b)
  | .mul r a b => next.put r (s.get a * s.get b)
  | .div r a b => next.put r (s.get a / s.get b)
  | .load r a => next.put r (widen (s.read (s.get a)))
  | .store r a => next.write (s.get a) (byte (s.get r))
  | .branch t a b dest =>
    if t.holds (s.get a) (s.get b) then { s with pc := dest } else next
  | .jump dest => { s with pc := dest }
  | .call dest => { s.put .lr next.pc.toUInt64.toBitVec with pc := dest }
  | .ret r => { s with pc := Int64.ofUInt64 (UInt64.ofBitVec (s.get r)) }

def step (code : Graph) (s : State) : Except String State := do
  let some op := code[index s.pc]? | throw "Invalid interpreter PC"
  return eval s op

/-- The editor passes a zero-terminated ASCII line into page zero. -/
def submit (s : State) (line : List UInt8) : State :=
  (line ++ [0]).zipIdx.foldl (fun w (b, i) => w.write (.ofNat 64 i) b) { s with pc := 0 }

end GWBasic.Session.Engine
