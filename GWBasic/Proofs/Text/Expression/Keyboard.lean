import GWBasic.Proofs.Text.Expression.Finish
import GWBasic.Proofs.Text.Expression.Key

/-! Plug the proof for all INKEY$ replies into the continuation
for an ordinary operand. No preselection of a device reply is needed. -/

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


theorem keyboard (repair : Correction P) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (key::xs) textpc%L.keyFunction s m)
    (enough : budget st (key::xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (key::xs) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args (key::xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  let left := 2328135 + st.credit + 500000 * ((args (key::xs)).length-1)
  have shorter := h.input.afterKey.2.shorter
  have cap := h.capacity
  have pay : left + 38 + 5*size xs ≤ gas := by
    unfold budget at enough
    rw [show size (key::xs) = size xs + 1 from rfl] at enough
    unfold left;omega
  apply keyPrimary pending k h.machine (by omega) h.active.here.slot h.input h.cursor pay
  · intro t u g fr after kept le
    have active := (Kept.upper (n := n) kept).active fr h.active after
    exact active.syntaxError repair pending (by unfold left at le;omega)
  · intro ys t u g answer input used fr after kept cur val idx le
    have lt := used.shorter
    have result := h.advance fr after kept input cur (by omega)
    exact cont used result ⟨val,fun _ _ => by have := h.stack.floor;omega⟩ (by unfold left at le;unfold budget;omega)


end GWBasic.Proofs.Text.Expression
