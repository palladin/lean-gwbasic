import GWBasic.Proofs.Text.Assignment.Named
import GWBasic.Proofs.Text.Assignment.Bank

/-! An assignment commits either to a fixed slot or to a previously resolved named cell. -/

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


def put (w : Spec.Workspace) (s : Symbol) (ix : List Nat) (v : Datum) : Spec.Action Spec.Workspace := do
  if let some var := s.scalar ix then return {w with vars := w.vars.write var (← v.number)}
  let (b, index) ← Spec.Action.resolve w s ix
  let updated := { b with cells := b.cells.setIfInBounds index v }
  Spec.Action.updateEnv fun e => { e with bindings := e.bindings.map fun item =>
    if item.name == s && item.dimensions == b.dimensions then updated else item }
  return w

theorem storeEq : Spec.Action.store w sym ix v = (sym.coerce v >>= put w sym ix) := rfl

theorem putNamed (array : sym.scalar ix = none) (chosen : Symbols.Selected env sym ix row j pos)
    (st : Spec.State) :
    perform .terminal st loc env (put w sym ix v) done = done (update env row j v) st w := by
  rw [put,array]
  simp only [Spec.Action.resolve,Action.bind,Action.environment,chosen.found,chosen.index,
    Action.pure,Action.modifyEnv]
  rw [←chosen.name]
  rfl

theorem change (place : Place env sym ix pos) (typed : Typed sym v)
    (live : Live w env shadow pc s m)
    (write : Writes s t pos (payload v) regs) (after : At n dst t u)
    (high : CPU.PreservesUpper m.data u.data) :
    ∃ (work packed : Spec.Workspace) (e : Runtime), e.column = env.column ∧ e.stack = env.stack ∧
      work.lines = w.lines ∧ packed.lines = shadow.lines ∧ Saved work e packed t u ∧ Stored packed t ∧
      perform .terminal (env.state w pending) loc env (put w sym ix v) done =
        done e (e.state w pending) work := by
  cases place with
  | bank i k a kind =>
    cases v with
    | str x => cases typed with | text eq => rw [eq] at kind;contradiction
    | num value =>
      obtain ⟨saved,mem⟩ := fixed live.saved kind typed write high
      refine ⟨bank w i k value,bank shadow i k value,env,rfl,rfl,rfl,rfl,saved,mem live.stored,?_⟩
      rw [put,a]
      rfl
  | @named row j pos array chosen =>
    obtain ⟨lo,hi⟩ := namedRange chosen live.saved.fits
    exact ⟨w,shadow,update env row j v,rfl,rfl,rfl,rfl,named chosen live.saved typed write after high,
      stored live.stored lo live.saved.table typed write hi,putNamed array chosen _⟩

end GWBasic.Proofs.Text.Assignment
