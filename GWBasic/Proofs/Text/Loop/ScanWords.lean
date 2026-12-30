import GWBasic.Proofs.Text.Conditional.Source
import GWBasic.Proofs.Interactive.Loop.Scan
import GWBasic.Proofs.Text.Frames.Loose
import GWBasic.Proofs.Text.Expression.Punctuation
import GWBasic.Proofs.Text.Loop.Mark

/-! The FOR search tracks nesting and NEXT lists. A comma counts only while scanning a list outside strings, comments and DATA. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}
open Control.Stack (Loose Plain alignedShape)
open Screen (Aligned)
open Spec (scanNext findNext)
open Entry.Flow (space_free)
variable {x : Token} {list : Bool} {depth : Nat}


inductive Visit
  | nest
  | close
  | skip (list : Bool)
  deriving DecidableEq

open Entry.Flow.Loop.Search (stopList)

def visit (x : Token) (list : Bool) :=
  if x == .keyword .forLoop then Visit.nest
  else if x == .keyword .nextLoop || (list && x == .char ',') then Visit.close
  else Visit.skip (list && !stopList x)

def scanned (depth : Nat) (xs : Code) : Visit → Sum Nat Code
  | .nest => scanNext.loop (depth+1) false (unpack xs)
  | .close => match depth with
    | 0 => .inr (unpack (spaces xs))
    | n+1 => scanNext.loop n true (unpack xs)
  | .skip list => scanNext.loop depth list (unpack xs)

private theorem ordinary (depth : Nat) (list : Bool) (x : Token) (a : Tokens xs) :
    scanNext.loop depth list (x::unpack xs) = scanned depth xs (visit x list) := by
  rw [Entry.Flow.Loop.Search.cons,visit]
  split
  · rfl
  split
  · cases depth with
    | zero => exact congrArg Sum.inr a.source
    | succ => rfl
  rfl

private theorem letters (depth : Nat) (list : Bool)
    (all : ∀ t ∈ ys, visit t list = .skip list) :
    scanNext.loop depth list (ys++unpack xs) = scanNext.loop depth list (unpack xs) := by
  induction ys with
  | nil => rfl
  | cons t ys ih =>
    have eq := all t (by simp)
    rw [visit] at eq
    split at eq
    · contradiction
    split at eq
    · contradiction
    rename_i noF noN
    rw [List.cons_append,Entry.Flow.Loop.Search.cons,ite_eq_right noF,ite_eq_right noN]
    change scanNext.loop _ (_ && !stopList t) _ = _
    rw [Visit.skip.inj eq]
    exact ih (fun u m => all u (by simp [m]))

theorem scanWord (depth : Nat) (list : Bool) (a : Tokens (x::xs)) :
    scanNext.loop depth list (unpack (x::xs)) = scanned depth xs (visit x list) := by
  cases x with
  | char c =>
    change scanNext.loop _ _ (Record.expandByte c ++ unpack xs) = _
    by_cases small : c.toNat ≤ 126
    · rw [Record.expandByte,ite_eq_left small]
      exact ordinary _ _ _ a.tail
    have high : ∀ b : UInt8, 126 < b.toNat → ∀ l : Bool,
        visit (.char (Char.ofNat b.toNat)) l = .skip l ∧
        ∀ t ∈ Record.expandByte (Char.ofNat b.toNat), visit t l = .skip l := by decide +kernel
    specialize high c.toNat.toUInt8
    rw [Statement.char_code a.ok,Entry.Store.Extended.printable_byte (a.ok c (by simp))] at high
    obtain ⟨eq,safe⟩ := high (by omega) list
    rw [eq]
    exact letters _ _ safe
  | _ => exact ordinary _ _ _ a.tail

end GWBasic.Proofs.Text.Loop
