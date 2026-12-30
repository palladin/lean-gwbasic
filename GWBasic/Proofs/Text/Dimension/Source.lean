import GWBasic.Proofs.Text.Evaluation.End
import GWBasic.Proofs.Text.Evaluation.Check

/-! Unroll the specification's DIM list one declaration at a time. -/

namespace GWBasic.Proofs.Text.Dimension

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

open Evaluation
open Spec (Symbol Binding)
open Spec.Action (allocate)
variable {sym : Symbol} {ix steps : List Nat} {tail : Code} {i : Nat}


abbrev State := Option Unit × Code

def item (w : Spec.Workspace) (_ : Nat) (st : State) : Spec.Action (ForInStep State) := do
  let rest := st.2
  let (s, ix, tail) ← Spec.Expression.target w rest
  Spec.Action.expect (!ix.isEmpty)
  discard (allocate w s ix)
  if tail.isEmpty then return .done (some (), rest)
  let .char ',' :: more := tail | do
    throw (.basic .syntaxError)
    return .yield (none,rest)
  return .yield (none, spaces more)

def loop (w : Spec.Workspace) (steps : List Nat) (xs : Code) : Spec.Action Unit := do
  let st ← forIn steps (none,xs) (item w)
  match st.1 with
  | some r => pure r
  | none => throw (.basic .syntaxError)

theorem setup : Spec.Session.setup "DIM" w xs = loop w (List.range' 0 xs.length) xs := by
  rw [Spec.Session.setup]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  unfold loop
  congr 1
  funext st
  obtain ⟨_|x,tail⟩ := st <;> rfl

theorem ignoreResult (x : Spec.Action Binding) : discard x = x >>= fun _ => pure PUnit.unit := by
  rfl

def run (w : Spec.Workspace) (pending : Spec.Pending) (loc : Option Nat)
    (lines : List Spec.Line) (tail : Code) (steps : List Nat) (env : Runtime) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (loop w steps xs) (resume loc lines tail)

def restOfList (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (steps : List Nat)
    (xs : Code) : Action.Done Binding := fun env st _ =>
  match xs with
  | .char ',' :: more => perform .terminal st loc env (loop w steps (spaces more)) (resume loc lines tail)
  | _ => finish loc lines tail env st xs

def declare (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (steps : List Nat) :
    Action.Done (Symbol × List Nat × Code) := fun env st data =>
  if data.2.1.isEmpty then lift env (Spec.report .terminal st loc .syntaxError)
  else perform .terminal st loc env (allocate w data.1 data.2.1)
    (restOfList w loc lines tail steps data.2.2)

theorem one : run w pending loc lines tail (i::steps) env xs =
    perform .terminal (env.state w pending) loc env (Spec.Expression.target w xs)
      (declare w loc lines tail steps) := by
  rw [run,loop,List.forIn_cons]
  simp only [item,Action.bind,ignoreResult,Action.pure]
  congr 1
  funext e st data
  obtain ⟨s,ix,ys⟩ := data
  cases ix with
  | nil => rfl
  | cons i ix =>
    simp only [declare,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    simp only [Spec.Action.expect,Bool.not_false,ite_true,Action.pure]
    congr 1
    funext d u b
    cases ys with
    | nil => rfl
    | cons t ts =>
      unfold restOfList
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
      split
      · rename_i h
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        simp only [Action.pure,loop,Action.bind]
      · rfl

end GWBasic.Proofs.Text.Dimension
