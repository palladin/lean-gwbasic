import GWBasic.Proofs.Text.Expression.First
import GWBasic.Proofs.Text.Expression.More

/-! Induction on the specification's local parse depth. Machine fuel
is counted independently through each actual instruction path. -/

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

variable {zs : Code}

theorem recursion (repair : Correction P) (named : Named P) (binary : InfixCase P) (fuel : Nat) :
    Parse P fuel ∧ More P fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    have step : Parse P fuel := by
      intro w shadow env r loc lines last dst st n xs prec s m gas pending k h init scope depth enough cont
      obtain ⟨i,rfl⟩ := splitGas fuel 2
      have sub : ∀ j ≤ i, Parse P j := fun j le => (ih j (by omega)).1
      have after : More P i := (ih i (by omega)).2
      rw [parse,h.input.spaces]
      change Matches (Related P) (perform .terminal _ loc env
        (primary w (i+1) (args xs) >>= fun a =>
          Spec.Expression.more w (i+1) prec a.1 a.2) k) _
      rw [Action.bind]
      have le : 4 * (args xs).length ≤ i := by omega
      exact first repair named sub h init le enough (next after scope h.room le cont)
    refine ⟨step,more binary ?_ (fun i lt => (ih i lt).2)⟩
    intro i le
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact step
    · exact (ih i lt).1

theorem read (repair : Correction P) (named : Named P) (binary : InfixCase P) : Read P := by
  intro w shadow env loc lines last r xs s m pc dst gas pending k ok input src active cur scratch bl plain enough cont
  obtain ⟨g,rfl⟩ := splitGas gas 7
  obtain ⟨t,u,h,init,eq⟩ := Top.enter ok input src active cur scratch bl plain g
  have price : budget {} xs + 60 ≤ g := by
    have := input.length
    have := input.bytes
    change 2328135 + 0 + 500000 * (args xs).length + 5 * size xs + 60 ≤ g
    omega
  rw [eq,Spec.Expression.read]
  apply (recursion repair named binary (4 * (args xs).length + 4)).1 pending k h init (.outer rfl) (by omega) price
  intro e ys n a b v gas used done top val pay
  change Continuation P w shadow r loc lines last pending (rest xs) dst k at cont
  rw [←used.next] at cont
  exact finish top val done.all pay cont

end GWBasic.Proofs.Text.Expression
