import GWBasic.Proofs.Text.Expression.Calls.LinkFrame
import GWBasic.Proofs.Text.Expression.Scanned
import GWBasic.Proofs.Interactive.Conversion.Calls
import GWBasic.Proofs.Spec.Numeric

/-! Model both exits from the integer helpers. A successful call restores SP. A diagnostic may abandon a nested frame. -/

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

namespace Coercion

open Calls (Link Slot Space)
open Interactive.Entry.Packed (width)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended.Conversion (convert checkValue exitPC Stage Checked)
open Spec (Diagnostic Value)
variable {p q cap j : Nat} {next target : Int64} {x : Value} {z : Int16}


abbrev Answer := Except Diagnostic Int16

def numeric (x : Value) : Answer :=
  match x.convert .integer with
  | some (.integer z) => .ok z
  | _ => .error .overflow

def integer : Datum → Answer
  | .str _ => .error .typeMismatch
  | .num x => numeric x

def byte (v : Datum) : Answer := do
  let z ← integer v
  if 0 ≤ z.toInt ∧ z.toInt < 256 then return z
  throw .illegal

def asInt (a : Answer) : Spec.Action Int :=
  match a with
  | .ok z => pure z.toInt
  | .error d => throw (.basic d)

def asNat (a : Answer) : Spec.Action Nat :=
  match a with
  | .ok z => pure z.toInt.toNat
  | .error d => throw (.basic d)

theorem integer_eq (v : Datum) : v.integer = asInt (integer v) := by
  cases v with
  | str => rfl
  | num x =>
    change (do
      let some (.integer z) := x.convert .integer | throw (.basic .overflow)
      return z.toInt : Spec.Action Int) = asInt (numeric x)
    unfold numeric
    cases x.convert .integer with
    | none => rfl
    | some a => cases a <;> rfl

theorem byte_eq (v : Datum) : v.natural 255 = asNat (byte v) := by
  rw [Datum.natural,integer_eq]
  unfold byte
  cases integer v with
  | error => rfl
  | ok z =>
    change (do
      Spec.Action.expect (0 ≤ z.toInt && z.toInt ≤ 255) .illegal
      return z.toInt.toNat : Spec.Action Nat) =
      asNat (if 0 ≤ z.toInt ∧ z.toInt < 256 then .ok z else .error .illegal)
    have bound : (decide (0 ≤ z.toInt) && decide (z.toInt ≤ 255)) = true ↔
        0 ≤ z.toInt ∧ z.toInt < 256 := by simp;omega
    split
    · rename_i h;rw [bound.mpr h];rfl
    · rename_i h;rw [Bool.eq_false_iff.mpr (mt bound.mp h)];rfl

abbrev regs : List XReg := [.X30,.X8,.X0,.X14,.X15,.X17,.X19,.X20,.X21,.X22,.X23]

inductive Exit (p : Nat) (dst : Int64) : Answer → Nat → Int64 → CPU.State → Prop
  | ok {x : Int16} {s : CPU.State} (val : Holds s (.integer x)) : Exit p dst (.ok x) p dst s
  | error {d : Diagnostic} {q : Nat} {s : CPU.State} : Exit p dst (.error d) q (Control.failure d) s

def Run (n p : Nat) (dst : Int64) (ans : Answer) (need gas : Nat) (pc : Int64)
    (s : CPU.State) (m : MachineState) : Prop :=
  At n pc s m ∧ ∃ g q final t u, need ≤ g ∧ Frame s t regs ∧ At n final t u ∧ Space u.data q ∧
    Calls.Preserved p m.data u.data ∧ Exit p dst ans q final t ∧
    Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u)

variable {ans : Answer}

theorem Run.before (start : At n pc s m) (h : Run n p dst ans need j next t u) (f : Frame s t regs)
    (k : Calls.Preserved p m.data u.data)
    (eq : Console.cycle .terminal gas (.running none m) = Console.cycle .terminal j (.running none u)) :
    Run n p dst ans need gas pc s m := by
  obtain ⟨_,g,q,final,z,b,le,fr,last',sp,kept,exit,same⟩ := h
  exact ⟨start,g,q,final,z,b,le,f.trans fr,last',sp,k.trans kept,exit,eq.trans same⟩

end Coercion

end GWBasic.Proofs.Text.Expression
