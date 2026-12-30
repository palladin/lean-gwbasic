import GWBasic.Proofs.Text.Assignment.Delimiter
import GWBasic.Proofs.Text.Evaluation.Lookup

/-! BASIC resolves the destination before testing the equals sign and evaluates the right-hand side before storing. -/

namespace GWBasic.Proofs.Text.Assignment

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

open Expression.Symbols
open Spec (NumericType Value)
variable {other : Spec.Environment} {row : Binding} {older newer rows : List Binding}
  {j pos : Nat} {ty : NumericType} {letter : Fin 26} {value : Value}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
variable {x : String} {done : Action.Done Spec.Workspace}


def rhs (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (sym : Symbol)
    (ix : List Nat) (xs : Code) (env : Spec.Environment) (st : Spec.State) :=
  match xs with
  | .char '=' :: raw => perform .terminal st loc env (Spec.Expression.read w raw) (accept w loc lines tail sym ix)
  | _ => lift env (Spec.report .terminal st loc .syntaxError)

/-- Both assignment and LINE INPUT resolve a target before validating what follows it. -/
abbrev Destination := Code → Symbol → List Nat → Code → Spec.Environment → Spec.State → Spec.Session.Transition

def resolveTarget (w : Spec.Workspace) (loc : Option Nat) (nextAt : Destination) (tail : Code) :
    Action.Done Target := fun env st data =>
  let next := nextAt tail data.1 data.2.1 data.2.2
  if (data.1.scalar data.2.1).isNone then
    perform .terminal st loc env (Spec.Action.resolve w data.1 data.2.1) (fun e t _ => next e t)
  else next env st

def resolved (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail : Code) :=
  resolveTarget w loc (rhs w loc lines) tail

theorem ignoreCell (x : Spec.Action (Binding × Nat)) : discard x = x >>= fun _ => pure PUnit.unit := rfl

theorem source :
    perform .terminal (env.state w pending) loc env (Spec.Session.assignment w xs) (continueAt loc lines tail) =
    perform .terminal (env.state w pending) loc env (Spec.Expression.target w xs) (resolved w loc lines tail) := by
  rw [Spec.Session.assignment,Action.bind]
  congr 1
  funext e st target
  obtain ⟨sym,ix,ys⟩ := target
  cases lookup : (sym.scalar ix).isNone <;>
    simp only [resolved,resolveTarget,ignoreCell,lookup,Bool.false_eq_true,ite_true,ite_false,Action.bind,Action.pure,rhs]
  case' true =>
    congr 1
    funext d u pair
  all_goals
    split
    · simp only [Action.bind]
      congr 1
      funext env t result
      obtain ⟨v,_|more⟩ := result <;> rfl
    · rename_i no
      split
      · exact False.elim (no _ rfl)
      · rfl

end GWBasic.Proofs.Text.Assignment
