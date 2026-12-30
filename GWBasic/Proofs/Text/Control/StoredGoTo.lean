import GWBasic.Proofs.Text.Control.GoTo
import GWBasic.Proofs.Text.Control.Restart

/-! Stored GOTO, with the editor's syntax-correction path factored out.
Both a successful search and the self-jump return to a break request. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry.Flow (packed head size splitArgs)
open Interactive.Entry.Reader (digit)
open Statement (handler body)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

def Correction (P : Invariant) : Prop :=
  ∀ (st : Spec.State) {env shadow pre r post s m gas sp}, Live st.work env shadow textpc%L.syntax s m sp →
    Position st.work shadow pre (r::post) → s.get .X24 = 1 → s.get .X12 = .ofNat 64 r.number →
    st.column ≤ 80 → s.get .X13 = .ofNat 64 st.column → 2000000 ≤ gas →
    Matches (Related P) (Spec.Session.lift env
      (Spec.report .terminal st (some r.number) .syntaxError))
      (Console.cycle .terminal gas (.running none m))

variable {w shadow : Spec.Workspace} {env : Runtime} {P : Invariant}

theorem GoTo.stored (cmd : Running w env shadow) (h : handler (body cmd.row) = .goTo)
    (correct : Correction P) : Matches (Related P) cmd.spec cmd.run := by
  obtain ⟨xs,start,a⟩ := starts (k := .goTo) cmd.ok h
  have here := cmd.live
  rw [h] at here
  have cur := cmd.cursor
  rw [Statement.physical cmd.ok,start] at cur
  obtain ⟨g,t,u,ge,fr,last,atArg,same⟩ := GoTo.inspect here a cur cmd.enough
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .goTo :: unpack xs at parsed
  rw [Running.run,same,Running.spec,Spec.Session.dispatch,Running.positionAt]
  dsimp only
  rw [parsed]
  change Matches _ (Spec.Session.lift env (Spec.execute .terminal
    (env.state w (.statement cmd.positionAt)) cmd.positionAt)) _
  have split := Interactive.Entry.Flow.parse_command parsed (by decide)
  rw [Spec.execute]
  change Spec.parseStatement cmd.positionAt.body = _ at split
  rw [split,Spec.Parser.command,a.source]
  unfold GoTo.branch at atArg
  have mode := (fr.reg _ (by decide)).trans cmd.mode
  have numReg := (fr.reg _ (by decide)).trans cmd.number
  have column := (fr.reg _ (by decide)).trans cmd.column
  by_cases d : digit (head (spaces xs))
  · rw [ite_eq_left d] at atArg
    obtain ⟨j,b,v,ys,n,lo,frame,_,small,value,⟨tail,num,_⟩,_,found,path⟩ :=
      Reference.call atArg a.rest last d (pc := textpc%L.seekLine) (textstep%GoTo.L.gotoArgument_16 _)
        (need := 677100) (gas := g) (by omega)
    rw [num,path]
    exact storedJump found cmd.position ((frame.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans cmd.base))
      ((frame.reg _ (by decide)).trans mode) ((frame.reg _ (by decide)).trans numReg)
      ((frame.reg _ (by decide)).trans column) ((cmd.frames.same fr.mem).same frame.mem) value small
      (.statement cmd.positionAt) cmd.row.source.body lo
  · rw [ite_eq_right d] at atArg
    rw [Interactive.Entry.Flow.reference_none a.rest.ascii (mt a.rest.digit_iff.mp d)]
    exact correct (env.state w (.statement cmd.positionAt)) atArg cmd.position mode numReg env.bound column (by omega)

end GWBasic.Proofs.Text.Control
