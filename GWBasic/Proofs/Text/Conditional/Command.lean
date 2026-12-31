import GWBasic.Proofs.Text.Conditional.Choose
import GWBasic.Proofs.Text.Evaluation.Atom
import GWBasic.Proofs.Text.Control.Failure
import GWBasic.Proofs.Text.Statement.Handler
import GWBasic.Proofs.Text.Evaluation.End

namespace GWBasic.Proofs.Text.Conditional

open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas compared compared_eq)
open Statement (Cursor Fragment handler body normalized Command semantic physical)
open Record (unpack)
open Spec (Code spaces Token Value)
open Kraken.AArch64 (MachineState)
open Control (Active SourceAt Tail Tokens)
open Spec.Parser (skipSeparators)
open Spec.Session (lift perform)
open Interactive.Entry.Store.Extended (tag)
open Evaluation (Focus focus atom bound)
open Expression (Consumed args budget)
open Expression.Temps (Count skipCost)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {loc : Option Nat} {lines : List Spec.Line} {gas stop : Nat} {xs ys : Code} {dst : Int64}
  {P : Invariant} {n : Nat} {b : UInt8} {r : Fragment} {pending : Spec.Pending} {x : Token}
  {value : Value} {v : Spec.Datum}

/-! A string condition fails at the type check. A numeric condition leaves the entire suffix available for ELSE. -/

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

/-! Every direct and stored IF splits just the condition for expression parsing and keeps the complete line for the selected arm. -/

theorem spec (cmd : Command w env) (start : normalized cmd.row = .keyword .branch :: xs)
    (a : Tokens xs) : cmd.spec = perform .terminal (env.state w cmd.pending) cmd.loc env
      (Spec.Expression.read w (args (spaces xs))) (checked cmd.loc cmd.following (spaces xs)) := by
  have parsed := semantic cmd.ok
  rw [start] at parsed
  change skipSeparators cmd.row.source.body = .keyword .branch :: unpack xs at parsed
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  have split : Spec.Parser.splitStatement (.keyword .branch :: unpack xs) =
      (.keyword .branch :: unpack xs,[]) := rfl
  rw [split]
  dsimp only
  rw [a.source,Action.bind]
  rfl

theorem correct (cmd : Command w env) (eq : handler (body cmd.row) = .branch)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following stop)
    (h : Active w env shadow cmd.loc cmd.following textpc%L.ifCmd s m)
    (cur : Cursor stop (body cmd.row) s) (scratch : Count m.data 0)
    (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,tokens⟩ := Control.starts (k:=.branch) cmd.ok eq
  rw [spec cmd start tokens]
  rw [physical cmd.ok,start] at cur
  have input := Expression.keyword cmd.ok start
  have full := Tail.start cmd.ok
  rw [start] at full
  have cost := Evaluation.skipBound (full.drop full.shape.step)
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,first,run⟩ := Focus.beginArgs cmd.ok input tokens src h (b:=keywordByte .branch) cur scratch
    (dst:=textpc%L.ifCmd_4) (textstep%L.ifCmd _) j
  rw [run]
  exact evaluate first cmd.pending (by omega)

theorem direct (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .branch) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

theorem stored (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .branch) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

end GWBasic.Proofs.Text.Conditional
