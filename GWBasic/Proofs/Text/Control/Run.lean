import GWBasic.Proofs.Text.Control.RunArgs
import GWBasic.Proofs.Text.Control.SourceAt

/-! Direct and stored RUN use one implementation and one proof.
A non-reference argument enters the typed expression evaluator. -/

namespace GWBasic.Proofs.Text.Control.Run

open Core AArch64 Interactive
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState)

variable {w shadow : Spec.Workspace} {env : Runtime} {s : CPU.State}
  {m : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop : Nat} {P : Invariant}
  {r : Fragment} {xs : Code}

def Value (P : Invariant) : Prop :=
  ∀ {w env shadow loc lines s m stop gas xs} (r : Fragment),
    CodeOK r.encoded.body → normalized r = .keyword .run :: xs →
    SourceAt w shadow r s loc lines stop →
    Active w env shadow loc lines textpc%L.runType s m →
    Cursor stop (packed (spaces xs)) s → Mem.loadBytes m.data.dmem 65944 8 = some Zero.bytes →
    131500000 ≤ gas →
    ¬ delimiter (head (spaces xs)) → head (spaces xs) ≠ 46 →
    ¬digit (head (spaces xs)) → ∀ pending,
    Matches (Related P) (Spec.Session.runFile .terminal env (env.state w pending) loc
      (splitArgs (unpack (spaces xs))).1)
      (Console.cycle .terminal gas (.running none m))

theorem correct (repair : Correction P) (value : Value P)
    (ok : CodeOK r.encoded.body) (cmd : handler (body r) = .run)
    (src : SourceAt w shadow r s loc lines stop)
    (live : Active w env shadow loc lines textpc%L.run s m) (cur : Cursor stop (body r) s)
    (scratch : Mem.loadBytes m.data.dmem 65944 8 = some Zero.bytes)
    (pending : Spec.Pending) (budget : Statement.reserve ≤ gas) :
    Matches (Related P) (Spec.Session.dispatch .terminal env (env.state w pending) ⟨loc,r.source.body,lines⟩)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,a⟩ := starts (k := .run) ok cmd
  rw [Statement.physical ok,start] at cur
  change Cursor stop (keywordByte .run :: packed xs) s at cur
  obtain ⟨g,t,u,ge,fr,last,atArg,upper,same⟩ := inspect drop check target cut (by decide) live a cur budget
  rw [specification w env pending loc lines ok start a,same]
  unfold branch at atArg
  have empty := Statement.empty_iff a.ok
  rw [a.source] at empty
  change _ ↔ delimiter (Interactive.Entry.afterSpaces (packed xs) |>.headD 0) at empty
  rw [a.bytes] at empty
  by_cases none : delimiter (head (spaces xs))
  · rw [ite_eq_left none] at atArg
    rw [empty.mpr none]
    exact all atArg pending (by omega)
  rw [ite_eq_right none] at atArg
  have point : head (spaces xs) = 46 ↔ begins (.char '.') (splitArgs (unpack (spaces xs))).1 :=
    a.rest.begins 46
  by_cases dot : head (spaces xs) = 46
  · rw [ite_eq_left dot] at atArg
    obtain ⟨tail,eq⟩ := point.mp dot
    rw [eq]
    exact atArg.syntaxError repair pending (by omega)
  rw [ite_eq_right dot] at atArg
  rw [other _ _ _ (mt empty.mp none) (mt point.mpr dot)]
  by_cases d : digit (head (spaces xs))
  · rw [ite_eq_left d] at atArg
    have le : size (spaces xs) ≤ stop := last.size
    have bound := last.fits
    obtain ⟨j,b,v,ys,n,lo,frame,_,small,num,⟨tail,parsed,_⟩,_,found,path⟩ :=
      Reference.call atArg.toLive a.rest last d (pc := textpc%L.runFrom_4) (textstep%L.runFrom _)
        (need := 678934) (gas := g) (by omega)
    rw [parsed,path]
    exact fromLine (atArg.keep frame found) num small pending (splitArgs (unpack (spaces xs))).2 lo
  · rw [ite_eq_right d] at atArg
    rw [Interactive.Entry.Flow.reference_none a.rest.ascii (mt a.rest.digit_iff.mp d)]
    exact value r ok start (src.keep fr) atArg last ((upper.memory _ _ (by decide) (by decide)).trans scratch) ge none dot d pending

theorem direct (repair : Correction P) (value : Value P) (cmd : Statement.Direct w env shadow)
    (h : handler (body cmd.row) = .run) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [h] at here
  exact correct repair value cmd.ok h (.direct cmd.buffer) (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.scratch cmd.pending cmd.enough

theorem stored (repair : Correction P) (value : Value P) (cmd : Running w env shadow)
    (h : handler (body cmd.row) = .run) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [h] at here
  exact correct repair value cmd.ok h (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.scratch (.statement cmd.positionAt) cmd.enough

end GWBasic.Proofs.Text.Control.Run
