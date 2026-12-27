import GWBasic.Session.Engine.Flow
import GWBasic.Session.Limits
import Std.Data.HashMap

namespace GWBasic.Session.Engine.Build

/-- Page zero is the editor input. The staging page holds a tokenized line.
Each integer scalar uses a sign byte followed by eight magnitude bytes. -/
def tokenBase : UInt16 := 256
def scalarBase : UInt16 := 512
def scalarSize : UInt16 := 9
def scalarEnd : UInt16 := scalarBase + 26 * scalarSize
def programBase : UInt16 := 1024

-- Check address arithmetic as naturals so a wrapped UInt16 cannot pass.
#guard capacity + 1 ≤ tokenBase.toNat
#guard tokenBase.toNat + capacity + 1 ≤ scalarBase.toNat
#guard scalarBase.toNat + 26 * scalarSize.toNat ≤ programBase.toNat
#guard programBase.toNat + programCapacity.toNat + 1 < 65536

/-- Labels exist only while assembling the fixed interpreter. -/
structure Draft where
  ops : Array (Option String × (Int64 → Op)) := #[]
  labels : Std.HashMap String Int64 := ∅
  serial : Nat := 0
  duplicate : Option String := none

abbrev Code := StateM Draft Unit

def fresh : StateM Draft String := do
  let i := (← get).serial
  modify fun s => { s with serial := i + 1 }
  return s!"_{i}"

def mark (name : String) : Code := modify fun s =>
  { s with
    labels := s.labels.insert name (offset s.ops.size)
    duplicate := if s.labels.contains name then some name else s.duplicate }

def emit (op : Op) : Code := modify fun s =>
  { s with ops := s.ops.push (none, fun _ => op) }

def refer (label : String) (make : Int64 → Op) : Code := modify fun s =>
  { s with ops := s.ops.push (some label, make) }

def build (source : Code) : Except String Graph := do
  let s := (source.run {}).2
  if let some name := s.duplicate then throw s!"Duplicate interpreter label {name}"
  if s.ops.size ≥ 65536 then throw "Interpreter exceeds conditional branch range"
  let mut code := #[]
  for (label, op) in s.ops do
    if let some l := label then
      let some a := s.labels[l]? | throw s!"Missing interpreter label {l}"
      if index a ≥ s.ops.size then throw s!"Empty interpreter label {l}"
      code := code.push (op a)
    else
      code := code.push (op 0)
  return code

def mov (d : Var) (n : UInt16) := emit (.set d n)
def copy (d a : Var) := emit (.copy d a)
def add (d a b : Var) := emit (.add d a b)
def sub (d a b : Var) := emit (.sub d a b)
def mul (d a b : Var) := emit (.mul d a b)
def divide (d a b : Var) := emit (.div d a b)
def load (d a : Var) := emit (.load d a)
def store (r a : Var) := emit (.store r a)
def addN (d a : Var) (n : UInt16) : Code := do mov .imm n; add d a .imm
def subN (d a : Var) (n : UInt16) : Code := do mov .imm n; sub d a .imm
def mulN (d a : Var) (n : UInt16) : Code := do mov .imm n; mul d a .imm
def inc (r : Var) : Code := addN r r 1
def dec (r : Var) : Code := subN r r 1
def jump (l : String) : Code := refer l .jump
def call (l : String) : Code := refer l .call
def ret (r : Var := .lr) := emit (.ret r)
def signal (port : Port) := emit (.call port.address)
def test (t : Test) (a b : Var) (l : String) := refer l (.branch t a b)
def testN (t : Test) (r : Var) (n : UInt16) (l : String) : Code := do
  mov .imm n; test t r .imm l

def whenN (t : Test) (r : Var) (n : UInt16) (body : Code) : Code := do
  let done ← fresh
  let other := match t with | .eq => Test.ne | .ne => .eq | .lt => .ge | .ge => .lt
  testN other r n done
  body
  mark done

def repeatWhile (t : Test) (a b : Var) (body : Code) : Code := do
  let top ← fresh
  let check ← fresh
  jump check
  mark top
  body
  mark check
  test t a b top

def put (r : Var) : Code := do copy .out r; signal .put
def putN (b : UInt16) : Code := do mov .out b; signal .put
def text (s : String) : Code := do
  for b in s.toUTF8.data do putN b.toUInt16

end GWBasic.Session.Engine.Build
