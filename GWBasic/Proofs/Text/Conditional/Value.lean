import GWBasic.Proofs.Text.Conditional.Choose
import GWBasic.Proofs.Text.Evaluation.Atom
import GWBasic.Proofs.Text.Control.Failure

/-! A string condition fails at the type check. A numeric condition leaves the entire suffix available for ELSE. -/

namespace GWBasic.Proofs.Text.Conditional

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Control (Active Live SourceAt Tail Tokens)
open Expression (Input)
open Control.Path (exec more)
open Statement (Rest)
variable {i n : Nat} {b : UInt8} {r : Fragment} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Spec.Parser (skipSeparators)
open Spec (Token Keyword Value)
open Screen (Aligned)
open Interactive.Entry.Flow (space_free reference_none)
open Interactive.Entry.Packed (Holds)
open Spec.Session (lift)
open Interactive.Entry (get_compared)
open Interactive.Entry.Flow (head_cons Shape ContextMode)
open Interactive.Entry.Store.Extended (width tag tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps
variable {x : Token} {q : ContextMode} {c : Char}
variable {value : Value} {key : Keyword}
open Interactive.Entry.Flow.Conditional (depth found alternative_cons depth_le)
open Evaluation (Focus focus atom bound)
open Expression (Consumed args budget)
open Spec.Session (perform)
open Statement (Command semantic physical)
open Expression.Temps (Count skipCost)
variable {v : Spec.Datum}

def selected (loc : Option Nat) (lines : List Spec.Line) (xs : Code) : Action.Done (Value × Code) :=
  fun e st (value,tail) => lift e (Spec.chooseArm .terminal st ⟨loc,[],lines⟩ value
    ((unpack xs).drop ((args xs).length - tail.length)))

def checked (loc : Option Nat) (lines : List Spec.Line) (xs : Code) : Expression.Success :=
  fun e st (v,tail) => perform .terminal st loc e (do pure (← v.number,tail)) (selected loc lines xs)

theorem check (h : Focus w env shadow r loc lines stop n ys textpc%L.ifCmd_8 s m)
    (used : Consumed xs ys) (result : Expression.Returned s m.data v) (pending : Spec.Pending)
    (enough : 2100002 ≤ gas) :
    Matches (Related P) (checked loc lines xs env (env.state w pending) (v,args ys))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  have cmp : Frame s (compared s .X15 1) [] := Frame.refl.cmp
  obtain ⟨b,hb,kb,x⟩ := h.machine.step (textstep%L.ifCmd_8 s) (j+1)
  obtain ⟨u,hu,ku,y⟩ := hb.step (textstep%L.ifCmd_12 _) j
  rw [x,y]
  have next := h.move cmp hu (kb.trans ku)
  simp only [compared_eq,beq_iff_eq] at next
  cases result with
  | str tag slot =>
    rw [ite_eq_left tag] at next
    exact next.active.fail Control.Repair.correction .typeMismatch pending (by omega)
  | @num value val =>
    have num := val.width_eq
    have ne : s.get .X15 ≠ 1 := by rw [num];cases value.kind <;> decide
    rw [ite_eq_right ne] at next
    change Matches _ (lift env (Spec.chooseArm .terminal (env.state w pending)
      ⟨loc,[],lines⟩ value ((unpack xs).drop ((args xs).length-(args ys).length)))) _
    rw [used.taken.drop]
    exact choose next (val.frame cmp) pending (by omega)

theorem evaluate (h : Focus w env shadow r loc lines stop n xs textpc%L.ifCmd_4 s m)
    (pending : Spec.Pending) (enough : 131499998 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
        (Spec.Expression.read w (args xs)) (checked loc lines xs))
      (Console.cycle .terminal gas (.running none m)) := by
  apply atom h pending _ h.input.spaces (dst:=textpc%L.ifCmd_8) (textstep%L.ifCmd_4 _)
    (Nat.le_trans (bound h.input) enough)
  intro env' ys t u count v g used top result lo
  exact check (focus top) used result.result pending (by unfold budget at lo;omega)

end GWBasic.Proofs.Text.Conditional
