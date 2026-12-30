import GWBasic.Proofs.Text.Print.Spacing
import GWBasic.Proofs.Text.Print.Blanks
import GWBasic.Proofs.Text.Evaluation.Atom
import GWBasic.Proofs.Text.Expression.Coercion.Call
import GWBasic.Proofs.Text.Terminal.Value

/-! Each item consumes at least one source token. Reserve an extra 10000 instructions per remaining token to display the value and return to the list. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}
open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code Datum Value)
open Statement (Fragment)
variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow (head packed size)
open Expression (args rest budget Input Success Top Consumed)
open Expression.Temps (skipCost)
open Spec (spaces)
open Spec.Session (lift)
variable {steps : List Nat} {raw tail : Code} {trailing : Bool} {v : Datum}


def cost (xs : Code) := budget {} xs+10000*(args xs).length+10000

theorem base : 2338135 ≤ cost xs := by unfold cost budget; omega

theorem paid (used : Consumed xs ys) : cost ys+510000 ≤ cost xs := by
  have := used.shorter
  have := used.bytes
  unfold cost budget
  omega

def itemPC (trailing : Bool) : Int64 := if trailing then textpc%L.nextItem else textpc%L.itemEnd

def ListOK (P : Invariant) (steps : List Nat) : Prop :=
  ∀ {w env shadow r loc lines stop n xs s m gas} (trailing : Bool),
    Focus w env shadow r loc lines stop n xs (itemPC trailing) s m →
    (args xs).length ≤ steps.length → (pending : Spec.Pending) → cost xs ≤ gas →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
       (loop w env.width steps (args xs) trailing) (Evaluation.resume loc lines (rest xs)))
       (Console.cycle .terminal gas (.running none m))


private theorem credit (a b : Nat) (h : a+10000*b+10000 ≤ gas+400) :
    a+(10000*b+9500)+67 ≤ gas := by
  rw [←Nat.add_assoc,Nat.add_assoc (a+10000*b)]
  generalize a+10000*b = c at h ⊢
  omega

/-- Reading an operand pays for its display and keeps enough fuel for the remaining items. -/
theorem readItem (h : Focus w env shadow r loc lines stop n xs pc s m)
    (trim : spaces raw = args xs) (pending : Spec.Pending) (done : Success)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.atom (s.put .X30 dst.toUInt64.toBitVec)))
    (enough : cost xs ≤ gas+400)
    (cont : ∀ {e ys t u count d g}, Consumed xs ys →
      Top w e shadow r loc lines stop dst
        {Evaluation.outer env s m.data with credit := 10000*(args xs).length+9500}
        count ys dst t u → Expression.ValueAt 0 count t u.data d → e.width = env.width →
      cost ys + 9459 ≤ g →
      Matches (Related P) (done e (e.state w pending) (d,args ys))
        (Console.cycle .terminal g (.running none u)))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw) done)
      (Console.cycle .terminal gas (.running none m)) := by
  refine Evaluation.atomWithCredit (gas:=gas) (10000*(args xs).length+9500) h pending done trim bl
    (credit _ _ enough) ?_ plain
  intro e ys t u count d g used top result pay
  change 2328135+(10000*(args xs).length+9500)+500000*(args ys).length+5*size ys ≤ g+41 at pay
  apply cont used top result (Terminal.width_kept (top.saved.history _ _ rfl).1)
  have := used.shorter
  change 2328135+0+500000*(args ys).length+5*size ys+10000*(args ys).length+10000+9459 ≤ g
  omega

end GWBasic.Proofs.Text.Print
