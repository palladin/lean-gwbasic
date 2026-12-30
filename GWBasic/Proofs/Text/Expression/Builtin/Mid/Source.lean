import GWBasic.Proofs.Text.Expression.Builtin.Mid.Result

/-! MID$ requires a positive start. The optional third expression is evaluated only after that check. -/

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

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


namespace Mid

open Temps (ptr position plus)
open High (HasByte writeByte)
open Literal (Copied)
variable {j count first : Nat} {e : MachineData} {c : Context st dst .mid}

open Spec.Action (expect)
open Spec.Expression (closing)

def ending (w : Spec.Workspace) (fuel : Nat) (x : String) (first : Nat) (xs : Code) :
    Spec.Action (Datum × Code) := do
  let (count, after) ← match xs with
    | .char ',' :: t => do
      let (a, endPos) ← parse w fuel 0 t
      pure (← a.natural 255, endPos)
    | _ => pure (255, xs)
  return (.str (((x.drop (first-1)).take count).copy), ← closing after)

theorem noCount (miss : ¬∃ ts, xs = .char ',' :: ts) :
    ending w fuel x first xs = close (.str (((x.drop (first-1)).take 255).copy)) xs := by
  unfold ending
  split
  · exact False.elim (miss ⟨_,rfl⟩)
  · rfl

theorem third (valid : Tokens xs) (input : Input r (spaces xs)) (state : Spec.State) (k : Success) :
    perform .terminal state loc env (ending w fuel x first (.char ',' :: args xs)) k =
      perform .terminal state loc env (Calls.byteAction w fuel (args (spaces xs)))
        (fun e s p => perform .terminal s loc e
          (close (.str (((x.drop (first-1)).take p.1).copy)) p.2) k) := by
  simp only [ending,parse_trim w fuel 0 valid input,Calls.byteAction,close,Action.bind,Action.pure]

def check (w : Spec.Workspace) (fuel : Nat) (x : String) (first : Nat) (xs : Code) :
    Spec.Action (Datum × Code) := do
  expect (first > 0) .illegal
  ending w fuel x first xs

def second (w : Spec.Workspace) (fuel : Nat) (x : String) (xs : Code) : Spec.Action (Datum × Code) := do
  let (arg, tail) ← parse w fuel 0 xs
  let first ← arg.natural 255
  check w fuel x first tail

theorem startCall (valid : Tokens xs) (input : Input r (spaces xs)) :
    afterFirst w fuel .mid v (.char ',' :: args xs) =
      (v.string >>= fun text => second w fuel text (args (spaces xs))) := by
  simp only [afterFirst,parse_trim w fuel 0 valid input]
  rfl

theorem absent (miss : ¬∃ ts, xs = .char ',' :: ts) :
    afterFirst w fuel .mid v xs = throw (.basic .syntaxError) := by
  rw [afterFirst]
  exact fun ts e => miss ⟨ts,e⟩

theorem parseStart (state : Spec.State) (k : Success) :
    perform .terminal state loc env (second w fuel x xs) k =
      perform .terminal state loc env (Calls.byteAction w fuel xs)
        (fun e s p => perform .terminal s loc e (check w fuel x p.1 p.2) k) := by
  rw [second,Calls.byteAction,Action.bind,Action.bind]
  congr 1
  funext e s arg
  cases arg
  simp only [Action.bind]
  rfl

theorem valid (pos : 0 < first) :
    check w fuel x first xs = ending w fuel x first xs := by
  simp only [check,expect,gt_iff_lt,pos,decide_true]
  rfl

end Mid

end Builtin

end GWBasic.Proofs.Text.Expression
