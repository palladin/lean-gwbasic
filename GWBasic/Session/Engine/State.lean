module

public import Kraken.AArch64.Semantics
public import Std.Data.ExtHashMap

@[expose] public section

namespace GWBasic.Session.Engine

open Kraken.AArch64 (XReg)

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

instance : LawfulBEq XReg where
  rfl := by intro r; cases r <;> rfl
  eq_of_beq := by intro r q h; cases r <;> cases q <;> first | rfl | contradiction

def mask (x : Word) : Word := x &&& 65535
def byte (x : Word) : UInt8 := (UInt64.ofBitVec x).toUInt8
def widen (x : UInt8) : Word := x.toUInt64.toBitVec

/-- A sparse logical memory. Unwritten bytes are zero. -/
abbrev Memory := Std.ExtHashMap Word UInt8

structure State where
  pc : Int64 := 0
  equal : Bool := false
  ge : Bool := false
  vars : Std.ExtHashMap XReg Word := ∅
  mem : Memory := ∅

def State.get (s : State) (r : XReg) : Word := s.vars[r]?.getD 0
def State.read (s : State) (a : Word) : UInt8 := s.mem[mask a]?.getD 0
def State.put (s : State) (r : XReg) (v : Word) : State :=
  { s with vars := s.vars.insert r v }
def State.write (s : State) (a : Word) (v : UInt8) : State :=
  { s with mem := s.mem.insert (mask a) v }

/-- The editor passes a zero-terminated ASCII line into page zero. -/
def submit (s : State) (line : List UInt8) : State :=
  (line ++ [0]).zipIdx.foldl (fun w (b, i) => w.write (.ofNat 64 i) b) { s with pc := 0 }

end GWBasic.Session.Engine
