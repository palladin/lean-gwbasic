import GWBasic.Proofs.Text.Expression.LiteralValue

/-! Agreement for a quoted primary in a direct or stored expression,
including the exact continuation and the remaining fuel guarantee. -/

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

variable {st : Stack} {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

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


open Literal (quote)

theorem literal (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (quote::xs) textpc%L.literalString s m)
    (enough : budget st (quote::xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (quote::xs) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args (quote::xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨cs,closed,ys,span,rfl⟩ := Literal.span h.input.aligned
  have tokens := Literal.tailTokens h.input.toTail.toTokens
  have used := span.used tokens
  have cap := h.capacity
  have shorter := used.shorter
  have len := span.length
  have cost := tokens.length
  have pay : budget st (spaces ys) + 26 + cs.length*10 + leading (packed ys)*5 ≤ gas := by
    unfold budget at enough ⊢
    rw [Literal.bytes] at enough
    omega
  obtain ⟨g,t,u,le,fr,after,kept,here,val,eq⟩ :=
    Literal.run h.machine span tokens h.cursor (by omega) (by omega) pay
  have result := h.advance fr after kept (span.input h.input) here (by omega)
  rw [span.literal tokens,Action.pure,eq]
  exact cont used result (val.weaken h.stack.floor) le


end GWBasic.Proofs.Text.Expression
