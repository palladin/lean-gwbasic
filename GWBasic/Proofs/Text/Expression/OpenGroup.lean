import GWBasic.Proofs.Text.Expression.GroupResult

/-! Enter a parenthesized expression. The conversion entry also
uses this proof with the destination width in X1. -/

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

theorem enter (repair : Correction P) (finish : Applied P kind) (sub : Parse P fuel)
    (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (.char '('::xs) pc s m)
    (init : Init s) (op : Frame s t [.X1]) (ready : At n textpc%L.pushOperator t u)
    (upper : CPU.PreservesUpper m.data u.data) (val : t.get .X1 = CPU.widen (code kind))
    (previous : Consumed ys (spaces xs)) (depth : 4 * (args ys).length ≤ fuel)
    (enough : budget st (.char '('::xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st ys pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (parse w fuel 0 (args xs) >>= result kind) k)
      (Console.cycle .terminal gas (.running none u)) := by
  obtain ⟨input,used,_⟩ := h.input.punct (by decide)
  have tail := h.input.toTail.toTokens.tail
  have pay := budget_punct used tail st (code kind)
  obtain ⟨g,rfl⟩ := splitGas gas (11+leading (packed xs)*5)
  obtain ⟨z,y,top,starting,x⟩ := Stack.pushed h init op ready upper val input used g
  rw [←Nat.add_assoc,x,parse_trim w fuel 0 tail input,Action.bind]
  exact sub pending _ top starting (.group st _ (tag kind)) (by have := previous.shorter;omega)
    (by omega) (next repair finish previous cont)

theorem parenthesis (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (.char '('::xs) textpc%L.pushOperator s m)
    (init : Init s) (depth : 4 * (args (.char '('::xs)).length ≤ fuel)
    (enough : budget st (.char '('::xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (.char '('::xs) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (primary w (fuel+1) (args (.char '('::xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨_,used,start⟩ := h.input.punct (by decide)
  have source : primary w (fuel+1) (.char '('::args xs) =
      (parse w fuel 0 (args xs) >>= result none) := by
    rw [primary]
    congr 1
  rw [start,source]
  exact enter repair plain sub pending k h init Frame.refl h.machine (.refl _) h.cursor.head
    used depth enough cont

end Group

end GWBasic.Proofs.Text.Expression
