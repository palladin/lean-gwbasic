import GWBasic.Proofs.Text.Expression.Grouped

/-! Composing a nested return with the surrounding statement
continuation, including malformed groups and type errors. -/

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

namespace Group
open Spec (NumericType Value Action)
variable {kind : Option NumericType} {zs : Code}

theorem next (repair : Correction P) (finish : Applied P kind) (used : Consumed xs ys)
    (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Parsed P w shadow r loc lines last dst (st.push (code kind)) ys 0 pending
      (fun e t a => perform .terminal t loc e (result kind a) k) := by
  intro env zs n s m v gas consumed done top val enough
  rw [budget_push] at enough
  obtain ⟨left,rfl⟩ := splitGas gas 67
  obtain ⟨g,t,u,le,h,out,op,x⟩ := Stack.check top val (tag kind) done.all left
  rw [x]
  dsimp only
  have ok := h.input.toTail.toTokens
  by_cases close : head zs = 41
  case neg =>
    rw [missing ok close]
    rw [Stack.closingPC,ite_eq_left close] at h
    exact h.active.syntaxError repair pending (by unfold budget at enough;omega)
  rw [Stack.closingPC,ite_eq_right (not_not_intro close)] at h
  obtain ⟨ts,rfl⟩ : ∃ ts, zs = .char ')' :: ts := Control.Path.symbol ok close
  obtain ⟨_,endPos,start⟩ := h.input.punct (by decide)
  rw [start,result,←trimmed ok.tail]
  by_cases ready : Ready (code kind) v
  case neg =>
    have yes : (Stack.isString v && code kind != 40) = true := by
      unfold Ready at ready
      simpa using ready
    rw [ite_eq_left yes] at h
    rw [mismatch ready]
    exact h.active.fail repair .typeMismatch pending (by unfold budget at enough;omega)
  rw [ite_eq_right (by rw [show (Stack.isString v && code kind != 40) = false from ready];decide)] at h
  have pay : budget st (spaces ts) + 500 + 2 + Temps.skipCost ts ≤ g := by
    have := ok.tail.length
    have := endPos.shorter
    unfold budget at enough ⊢
    rw [show size (.char ')'::ts) = size ts + 1 from rfl] at enough
    unfold Temps.skipCost;omega
  obtain ⟨j,rfl⟩ := splitGas g (2+Temps.skipCost ts)
  obtain ⟨q,a,last,ret,tag,y⟩ := Stack.eat h out op j
  rw [←Nat.add_assoc,y]
  exact finish pending k ((used.trans consumed).trans endPos) last ret tag ready (by omega) cont

end Group

end GWBasic.Proofs.Text.Expression
