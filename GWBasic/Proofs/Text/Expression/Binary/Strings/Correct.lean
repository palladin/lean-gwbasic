import GWBasic.Proofs.Text.Expression.Binary.Strings.Compare
import GWBasic.Proofs.Text.Expression.Binary.Strings.Append
import GWBasic.Proofs.Text.Control.Failure

/-! String operands on the non-logical path either concatenate, compare or raise a type error. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Strings

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared byte_widen)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code)
open Spec.Expression (Infix)
open Spec.Session (perform)
open High (Mapped HasByte writeByte)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {p q : Word} {b : UInt8} {x y : String} {op : Infix}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


theorem correct (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.stringLeft_8 s m)
    (lhs : ValueAt st.floor a s m.data (.str x)) (rhs : Right a n s m.data (.str y))
    (tag : s.get .X8 = CPU.widen (byte op)) (notAnd : op ≠ .andBits) (notOr : op ≠ .orBits)
    (enough : budget st xs + 2839 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.apply op (.str x) (.str y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 15
  obtain ⟨g,t,u,le,top,pair,code,eq⟩ := select h lhs rhs tag i
  have room : 2000000 ≤ g := by unfold budget at enough;omega
  rw [eq]
  cases op with
  | andBits => exact False.elim (notAnd rfl)
  | orBits => exact False.elim (notOr rfl)
  | power => exact top.active.fail repair .typeMismatch pending room
  | arithmetic ar =>
    cases ar with
    | plus => exact concatenate pending k top pair (by omega) cont
    | test rel => exact comparison (rel := rel) top pair code (by omega) cont
    | minus | times | divide | quotient | modulo =>
      exact top.active.fail repair .typeMismatch pending room

end GWBasic.Proofs.Text.Expression.Binary.Strings
