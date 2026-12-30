import GWBasic.Proofs.Text.Expression.More
import GWBasic.Proofs.Interactive.Expression.Save

/-! The priority and operator fields are separate bytes. A compound
comparison uses the sum of its two distinct character codes. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}


def byte : Infix → UInt8
  | .arithmetic op => Interactive.Entry.Flow.Expression.byte op
  | .power => 94
  | .andBits => 238
  | .orBits => 239

def level : Infix → UInt8
  | .arithmetic op => Interactive.Entry.Flow.Expression.priority op
  | .power => 31
  | .andBits => 37
  | .orBits => 38

theorem range (op : Infix) : 31 ≤ (level op).toNat ∧ (level op).toNat < 39 := by
  cases op with
  | arithmetic op => cases op <;> first | decide | rename_i rel; cases rel <;> decide
  | _ => decide

def rank (op : Infix) := precedence (level op).toNat

def joins (op : Infix) (b c : UInt8) :=
  level op = 36 ∧ (c = 60 ∨ c = 61 ∨ c = 62) ∧ c ≠ b

inductive Second (op : Infix) (b : UInt8) : Code → Code → Prop
  | one {xs : Code} (stop : ¬joins op b (head xs)) (value : CPU.widen b = CPU.widen (byte op)) :
      Second op b xs xs
  | two {c : Char} {xs : Code} (test : joins op b c.toNat.toUInt8)
      (value : CPU.widen b + CPU.widen c.toNat.toUInt8 = CPU.widen (byte op)) :
      Second op b (.char c :: xs) (spaces xs)

inductive Symbols (op : Infix) : Code → Code → Prop
  | first {x : Token} {xs ys : Code} (one : (tokenBytes x).length = 1)
      (priority : priority (tag x) = CPU.widen (level op)) (second : Second op (tag x) (spaces xs) ys) :
      Symbols op (x::xs) ys

structure Found (r : Fragment) (xs : Code) (op : Infix) (tail ys : Code) : Prop where
  source : infix? (args xs) = some (rank op,op,tail)
  input : Input r ys
  used : Consumed xs ys
  trimmed : args ys = spaces tail
  symbols : Symbols op xs ys

def Decoded (r : Fragment) (xs : Code) := ∃ op tail ys, Found r xs op tail ys

theorem Found.level_eq (found : Found r xs op tail ys) : priority (head xs) = CPU.widen (level op) := by
  cases found.symbols with
  | first _ eq _ => rw [head_cons];exact eq

end Binary

end GWBasic.Proofs.Text.Expression
