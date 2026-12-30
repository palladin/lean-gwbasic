import GWBasic.Proofs.Text.Evaluation.End

/-! Statement targets share name parsing and subscript evaluation with expressions. -/

namespace GWBasic.Proofs.Text.Evaluation

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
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

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Expression.Symbols
open Spec (Symbol)
abbrev Target := Symbol × List Nat × Code
variable {sym : Symbol} {ix : List Nat} {tail : Code} {i : Nat}
  {letter : Fin 26} {cs : List Char} {done : Action.Done Target}


def subscripts (w : Spec.Workspace) (s : Symbol) (xs : Code) : Spec.Action Target := do
  let .char '(' :: ts := xs | return (s, [], xs)
  let (ix, after) ← Spec.Expression.indices w (4 * ts.length + 4) ts
  return (s,ix,after)

theorem targetName (id : Symbols.Name r letter cs xs) :
    perform .terminal (env.state w pending) loc env
      (Spec.Expression.target w (args (source letter cs xs))) done =
    perform .terminal (env.state w pending) loc env
      (subscripts w (symbol env letter cs xs) (args (following xs))) done := by
  rw [Spec.Expression.target,Action.bind,Symbols.read id]
  rfl

theorem scalar (no : ¬∃ ts, xs = .char '(' :: ts) :
    perform .terminal (env.state w pending) loc env (subscripts w sym xs) done =
    done env (env.state w pending) (sym,[],xs) := by
  rw [subscripts,Action.pure]
  exact fun ts eq => no ⟨ts,eq⟩

theorem indexed :
    perform .terminal (env.state w pending) loc env (subscripts w sym (.char '(' :: xs)) done =
      perform .terminal (env.state w pending) loc env
        (Spec.Expression.indices w (4 * xs.length + 4) xs)
        (fun e state p => done e state (sym,p.1,p.2)) := by
  rw [subscripts,Action.bind]
  congr 1

theorem invalidName (bad : Spec.Session.typeLetter xs = none) (f : Action.Done (Symbol × Code)) :
    perform .terminal (env.state w pending) loc env (Spec.symbol xs) f =
      lift env (Spec.report .terminal (env.state w pending) loc .syntaxError) := by
  cases xs with
  | nil => rfl
  | cons t ts =>
    cases t with
    | char c =>
      by_cases a : c.isAlpha
      · have key : Spec.textKeywords.contains (Spec.identifier (.char c::ts)).1 := by
          simpa [Spec.Session.typeLetter,a,guard] using bad
        rw [Spec.symbol]
        dsimp only
        simp only [a,key,Spec.Action.expect,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
        rfl
      · rw [Spec.symbol]
        simp only [Spec.Action.expect,a]
        rfl
    | _ => rfl

theorem invalid (h : Input r xs) (bad : ¬Defaults.alpha (head xs)) :
    perform .terminal (env.state w pending) loc env (Spec.Expression.target w (args xs)) done =
      lift env (Spec.report .terminal (env.state w pending) loc .syntaxError) := by
  rw [Spec.Expression.target,Action.bind,invalidName (Defaults.badLetter h.toTail h.aligned bad)]

end GWBasic.Proofs.Text.Evaluation
