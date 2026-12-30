import GWBasic.Proofs.Text.Control.ReadCall
import GWBasic.Proofs.Text.Control.Keyword
import GWBasic.Proofs.Text.Control.Transfer
import GWBasic.Proofs.Text.Statement.Exit

/-! GOTO inspects the argument before calling readLineNumber.
A malformed reference and an absent record are distinct errors. -/

namespace GWBasic.Proofs.Text.Control.GoTo

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas SpaceLoop leading leading_le Context)
open Interactive.Entry.Flow (packed head size splitArgs)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Direct handler body)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

verify_text L.goto .. L.gotoArgument_16

def region : Block.Region where
  cut pc := pc == textpc%L.syntax || pc == textpc%L.gotoArgument_16

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

theorem drop : Drop region textpc%L.goto textpc%L.gotoArgument := by
  constructor
  · intro gas s; exact more (textstep%L.goto s)
  · change SpaceLoop exec textpc%L.gotoSpace textpc%L.gotoArgument
    space_steps more (textstep%L.gotoSpace) (textstep%L.gotoSpace_4)
      (textstep%L.gotoSpace_8) (textstep%L.gotoSpace_12)
      (textstep%L.gotoSpace_16) (textstep%L.gotoSpace_20)

def tests : List Interactive.Entry.Test.Case :=
  [⟨.lt,48,textpc%L.syntax⟩,⟨.ge,58,textpc%L.syntax⟩]

theorem check : Interactive.Entry.Test.Checks exec .X1 textpc%L.gotoArgument_16 textpc%L.gotoArgument tests := by
  text_chain L.gotoArgument to L.gotoArgument_16

theorem targetPC : ∀ b : UInt8, Interactive.Entry.Test.select textpc%L.gotoArgument_16 (CPU.widen b) tests =
    if digit b then textpc%L.gotoArgument_16 else textpc%L.syntax := by decide +kernel

variable {s : CPU.State} {stop gas : Nat} {xs : Code} {w shadow : Spec.Workspace}
  {env : Spec.Environment} {m : MachineState} {P : Invariant}

def branch (xs : Code) : Int64 :=
  if digit (head xs) then textpc%L.gotoArgument_16 else textpc%L.syntax

theorem inspect (live : Live w env shadow textpc%L.goto s m)
    (a : Tokens xs) (cur : Cursor stop (keywordByte .goTo :: packed xs) s) (budget : Statement.reserve ≤ gas) :
    ∃ g t u, 2200000+5+13*size (spaces xs) ≤ g ∧ Frame s t Changes ∧
      Cursor stop (packed (spaces xs)) t ∧ Live w env shadow (branch (spaces xs)) t u ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  have limit := cur.fits
  have le := cur.size
  rw [List.length_cons] at le
  have len := a.length
  change _ + _ = (packed xs).length at len
  unfold Statement.reserve at budget
  obtain ⟨k,rfl⟩ : ∃ k, gas = k+4+4+leading (packed xs)*6+1 :=
    ⟨gas-(9+leading (packed xs)*6),by omega⟩
  obtain ⟨v,fr,next,path⟩ := drop.run cur (k+4)
  rw [a.bytes] at next
  obtain ⟨g,t,lo,frame,test⟩ := check.runSegment v k
  rw [next.head,targetPC] at test
  change exec (k+4) textpc%L.gotoArgument v = exec g (branch (spaces xs)) t at test
  have cut : region.cut (branch (spaces xs)) = true := by unfold branch; split <;> decide +kernel
  obtain ⟨u,rep,upper,_,same⟩ := Block.reaches live.here.rep (path.trans (test.trans (Block.exit cut g t)))
  have keep := fr.trans (frame.weaken (by simp))
  exact ⟨g,t,u,by omega,keep,Reference.keep next frame,live.move keep rep upper,same⟩

theorem correct {env : Runtime} (cmd : Direct w env shadow) (h : handler (body cmd.row) = .goTo) :
    Matches (Related P) cmd.spec cmd.run := by
  obtain ⟨xs,start,a⟩ := starts (k := .goTo) cmd.ok h
  have here := cmd.here
  rw [h] at here
  have cur := cmd.cursor
  rw [Statement.physical cmd.ok,start] at cur
  obtain ⟨g,t,u,ge,fr,last,atArg,same⟩ := inspect (Live.direct cmd.saved cmd.work here) a cur cmd.enough
  have ctx := cmd.work.move fr
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .goTo :: unpack xs at parsed
  rw [Direct.run,same,Direct.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  change Matches _ (Spec.Session.lift env (Spec.execute .terminal (env.state w cmd.pending)
    ⟨none,cmd.row.source.body,[]⟩)) _
  rw [Spec.execute,Interactive.Entry.Flow.parse_command parsed (by decide),Spec.Parser.command,a.source]
  unfold branch at atArg
  by_cases d : digit (head (spaces xs))
  · rw [ite_eq_left d] at atArg
    obtain ⟨j,b,v,ys,n,lo,frame,_,small,value,⟨tail,num,_⟩,_,found,path⟩ :=
      Reference.call atArg a.rest last d (pc := textpc%L.seekLine) (textstep%L.gotoArgument_16 _) ge
    rw [num,path]
    exact directJump found (ctx.move frame) value small cmd.pending cmd.row.source.body (by omega)
  · rw [ite_eq_right d] at atArg
    rw [Interactive.Entry.Flow.reference_none a.rest.ascii (mt a.rest.digit_iff.mp d)]
    exact Statement.Exit.syntax_error atArg.saved ctx atArg.here (gas := g) (by omega)

end GWBasic.Proofs.Text.Control.GoTo
