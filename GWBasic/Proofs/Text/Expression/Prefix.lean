import GWBasic.Proofs.Text.Expression.Signed
import GWBasic.Proofs.Text.Expression.OpenGroup

/-! All three prefix operators share the same assembly entry. -/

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

namespace Unary

theorem prefixOp (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n xs (start (head xs)) s m)
    (init : Init s) (present : ¬delimiter (head xs)) (test : start (head xs) ≠ textpc%L.unary_48)
    (depth : 4 * (args xs).length ≤ fuel) (enough : budget st xs ≤ gas)
    (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (primary w (fuel+1) (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have tags : head xs = 43 ∨ head xs = 45 ∨ head xs = 40 := by
    apply Classical.byContradiction
    intro no
    apply test
    unfold delimiter at present
    rw [start,ite_eq_right present,ite_eq_right no]
  rcases tags with plus|minus|bracket
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '+'::ys := Control.Path.symbol h.input.toTail.toTokens plus
    exact sign sub pending k h init (Or.inl rfl) depth enough cont
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '-'::ys := Control.Path.symbol h.input.toTail.toTokens minus
    exact sign sub pending k h init (Or.inr rfl) depth enough cont
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '('::ys := Control.Path.symbol h.input.toTail.toTokens bracket
    exact Group.parenthesis repair sub pending k h init depth enough cont

end Unary

end GWBasic.Proofs.Text.Expression
