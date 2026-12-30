import GWBasic.Proofs.Text.Expression.Binary.Delivery
import GWBasic.Proofs.Text.Expression.Binary.Strings.Correct

/-! The common contract at each typed operator entry, after the dispatch tests. -/

namespace GWBasic.Proofs.Text.Expression

namespace Binary

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


def Operation (P : Invariant) (pc : Int64) (cost : Nat) (op : Infix) (left right : Datum) : Prop :=
  ∀ {w shadow env r loc lines last dst st a n xs s m gas} (pending : Spec.Pending) (k : Action.Done Datum),
    Top w env shadow r loc lines last dst st n xs pc s m →
    ValueAt st.floor a s m.data left → Right a n s m.data right →
    s.get .X8 = CPU.widen (byte op) → a ≤ n → budget st xs + cost ≤ gas →
    Result P w shadow r loc lines last dst st n xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.apply op left right) k)
      (Console.cycle .terminal gas (.running none m))

def Power (P : Invariant) :=
  ∀ x y, Operation P textpc%L.exponentiate 31871 .power (.num x) (.num y)

def Logical (P : Invariant) :=
  ∀ op, op = .andBits ∨ op = .orBits → ∀ left right,
    Operation P textpc%L.logical 31878 op left right

end Binary

end GWBasic.Proofs.Text.Expression
