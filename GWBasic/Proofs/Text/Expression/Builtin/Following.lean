import GWBasic.Proofs.Text.Expression.Builtin.Source

/-! Separate the first recursive parse from the continuation in each GW-BASIC function. -/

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

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}


open Spec.Expression (call closing unary repeatCharacter)
open Spec.Action (expect)

def multiple : Fn → Bool
  | .string | .mid => true
  | _ => false

def afterFirst (w : Spec.Workspace) (fuel : Nat) (f : Fn) (v : Datum) (rest : Code) :
    Spec.Action (Datum × Code) := do
  match f with
  | .string =>
    let count ← v.natural 255
    let .char ',' :: more := rest | throw (.basic .syntaxError)
    let (a, tail) ← parse w fuel 0 more
    return (← repeatCharacter count a, ← closing tail)
  | .mid =>
    let .char ',' :: more := rest | throw (.basic .syntaxError)
    let text ← v.string
    let (i, tail) ← parse w fuel 0 more
    let start ← i.natural 255
    expect (start > 0) .illegal
    let (count, after) ← match tail with
      | .char ',' :: t => do
        let (a, endPos) ← parse w fuel 0 t
        pure (← a.natural 255, endPos)
      | _ => pure (255, tail)
    return (.str (((text.drop (start-1)).take count).copy), ← closing after)
  | _ =>
    let tail ← closing rest
    return (← unary f.name v, tail)

theorem callAs (valid : Tokens xs) (input : Input r (spaces xs)) :
    openCall w (fuel+1) f (.char '(' :: args xs) =
      (parse w fuel 0 (args (spaces xs)) >>= fun (v,rest) => afterFirst w fuel f v rest) := by
  change call w (fuel+1) f.name (args xs) = _
  rw [call,parse_trim w fuel 0 valid input]
  cases f <;> rfl

end Builtin

end GWBasic.Proofs.Text.Expression
