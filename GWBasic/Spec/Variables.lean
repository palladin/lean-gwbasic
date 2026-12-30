import GWBasic.Spec.Control
import GWBasic.Spec.TextStorage
import GWBasic.Spec.Numeric.Functions

/-! Name resolution for scalars, arrays and byte strings. Single-letter
numbers use the existing scalar bank, including FOR and INPUT counters. -/
namespace GWBasic.Spec

open Core

inductive Datum where
  | num (value : Value)
  | str (bytes : String)
  deriving Repr, DecidableEq

inductive Error where
  | basic (d : Diagnostic)
  | message (text : String)
  | closed

structure Symbol where
  name : String
  kind : Option NumericType  -- none denotes the $ suffix
  deriving Repr, DecidableEq

structure Binding where
  name : Symbol
  dimensions : List Nat
  cells : Array Datum
  deriving Repr, DecidableEq

structure Environment where
  bindings : List Binding := []
  doubles : List Char := []
  segment : Option Nat := none
  bytes : List (Nat × UInt8) := []
  width : Nat := 80
  keyBar : Bool := true
  deriving Repr, DecidableEq

def Environment.clear (e : Environment) : Environment :=
  { e with bindings := [], doubles := [], segment := none }

/-- Errors preserve both earlier output and allocations, including
a variable first read inside an expression or a previous DIM item. -/
structure ActionState where
  column : Nat
  env : Environment

abbrev Action := ExceptT Error (StateT ActionState (Freer Effect))

namespace Action

def expect (p : Bool) (d := Diagnostic.syntaxError) : Action Unit :=
  unless p do throw (.basic d)

def column : Action Nat := return (← get).column
def setColumn (n : Nat) : Action Unit := modify fun s => {s with column := n}
def environment : Action Environment := return (← get).env
def updateEnv (f : Environment → Environment) : Action Unit :=
  modify fun s => {s with env := f s.env}

def write (s : String) : Action Unit := fun st =>
  s.toUTF8.data.toList.foldr (fun b t => Freer.impure (.writeByte b) fun _ => t)
    (Freer.pure (.ok (), st))

def liftEval : Evaluation α → Action α
  | .error d => throw (.basic d)
  | .ok a => pure a
  | .overflow rest => do write "Overflow\r\n"; setColumn 0; liftEval rest
  | .divisionByZero rest => do write "Division by zero\r\n"; setColumn 0; liftEval rest

def request (op : Effect α) : Action α := fun st => .impure op fun a => .pure (.ok a, st)

end Action

def Datum.number : Datum → Action Value
  | .num x => pure x
  | _ => throw (.basic .typeMismatch)

def Datum.integer (x : Datum) : Action Int := do
  let some (.integer n) := (← x.number).convert .integer | throw (.basic .overflow)
  return n.toInt

def Datum.natural (x : Datum) (limit := 32767) : Action Nat := do
  let n ← x.integer
  Action.expect (0 ≤ n && n ≤ limit) .illegal
  return n.toNat

def Datum.string : Datum → Action String
  | .str s => pure s
  | _ => throw (.basic .typeMismatch)

def Datum.int (n : Nat) : Datum := .num (.integer n.toInt16)

def symbol (xs : Code) : Action (Symbol × Code) := do
  let .char c :: _ := xs | throw (.basic .syntaxError)
  Action.expect c.isAlpha
  let (name, rest) := identifier xs
  Action.expect (!textKeywords.contains name)
  let name := (name.take 40).copy
  match rest with
  | .char '$' :: tail => return (⟨name, none⟩, spaces tail)
  | .char '%' :: tail => return (⟨name, some .integer⟩, spaces tail)
  | .char '#' :: tail => return (⟨name, some .double⟩, spaces tail)
  | .char '!' :: tail => return (⟨name, some .single⟩, spaces tail)
  | _ => return (⟨name, some (if (← Action.environment).doubles.contains c then .double else .single)⟩, spaces rest)

def Symbol.scalar (s : Symbol) (indices : List Nat) : Option Variable := do
  guard indices.isEmpty
  let [c] := s.name.toList | none
  return ⟨c, ← s.kind⟩

def Symbol.size (s : Symbol) : Nat :=
  match s.kind with
  | none => 256
  | some .integer => 2
  | some .single => 4
  | some .double => 8

def Symbol.zero (s : Symbol) : Datum :=
  s.kind.elim (.str "") (fun k => .num (.zero k))

def Symbol.coerce (s : Symbol) (v : Datum) : Action Datum := do
  match s.kind with
  | none => return .str (← v.string)
  | some k => return .num (← Action.liftEval ((← v.number).coerceTo k))

def Binding.size (b : Binding) := 56 + b.name.size * b.cells.size

def Binding.offset (b : Binding) (ix : List Nat) : Action Nat := do
  if ix.length != b.dimensions.length then throw (.message "Subscript out of range")
  let mut stride := 1
  let mut n := 0
  for i in ix, d in b.dimensions do
    if i ≥ d then throw (.message "Subscript out of range")
    n := n + i * stride
    stride := stride * d
  return n

def Environment.lookup (e : Environment) (s : Symbol) (array : Bool) :=
  e.bindings.find? fun b => b.name == s && (!b.dimensions.isEmpty) == array

namespace Action

def allocate (w : Workspace) (s : Symbol) (bounds : List Nat) : Action Binding := do
  let e ← environment
  if (e.lookup s (!bounds.isEmpty)).isSome then throw (.message "Duplicate Definition")
  let dims := bounds.map (· + 1)
  let count := dims.prod
  let occupied := textUsed w.lines + (e.bindings.map Binding.size).sum
  expect (occupied + 56 + s.size * count ≤ programCapacity.toNat) .memory
  let b : Binding := ⟨s, dims, Array.replicate count s.zero⟩
  updateEnv fun e => {e with bindings := b :: e.bindings}
  return b

/-- Referencing an undeclared named scalar creates a zero-valued cell.
A subscript requires a dimensioned array. -/
def resolve (w : Workspace) (s : Symbol) (ix : List Nat) : Action (Binding × Nat) := do
  if let some b := (← environment).lookup s (!ix.isEmpty) then
    return (b, ← b.offset ix)
  if !ix.isEmpty then throw (.message "Subscript out of range")
  return (← allocate w s [], 0)

def fetch (w : Workspace) (s : Symbol) (ix : List Nat) : Action Datum := do
  if let some v := s.scalar ix then return .num (w.vars.read v)
  let (b, i) ← resolve w s ix
  return b.cells[i]?.getD s.zero

def store (w : Workspace) (s : Symbol) (ix : List Nat) (value : Datum) : Action Workspace := do
  let v ← s.coerce value
  if let some var := s.scalar ix then return {w with vars := w.vars.write var (← v.number)}
  let (b, index) ← resolve w s ix
  let updated := { b with cells := b.cells.setIfInBounds index v }
  updateEnv fun e => { e with bindings := e.bindings.map fun item =>
    if item.name == s && item.dimensions == b.dimensions then updated else item }
  return w

end Action

/-- Only emulated addresses are visible. The equipment word advertises
a color adapter capable of displaying 40 or 80 columns. -/
def Environment.address (e : Environment) (offset : Nat) :=
  (16 * e.segment.getD 4096 + offset) % 1048576

def Environment.peek (e : Environment) (offset : Nat) : UInt8 :=
  let addr := e.address offset
  (e.bytes.lookup addr).getD (if addr == 0x410 then 0x20 else 0)

end GWBasic.Spec
