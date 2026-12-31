import GWBasic.Proofs.Text.Expression.LiteralValue

/-! Agreement for a quoted primary in a direct or stored expression,
including the exact continuation and the remaining fuel guarantee. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (packed)
open Statement (Fragment)
open Spec (Code spaces)
open Spec.Session (perform)
open Interactive.Entry (leading)
open Literal (quote)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {st : Stack}
  {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {n : Nat} {fuel : Nat}
  {pending : Spec.Pending} {k : Success}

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
