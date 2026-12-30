import GWBasic.Proofs.Text.Listing.Read
import GWBasic.Proofs.Text.Listing.Correction
import GWBasic.Proofs.Text.Control.Notice
import GWBasic.Proofs.Interactive.Listing.EditCommand

/-! EDIT by number or current line in direct and stored execution. -/

namespace GWBasic.Proofs.Text.Control.Editing

open Path
open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas SpaceLoop leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow.Editing (response parser)
open Interactive.Entry.Test (Checks)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {r : Fragment} {xs ys : Code} {pc dst : Int64} {P : Invariant}


verify_text L.editCmd .. L.editArgument_20
verify_text L.editSuffix .. L.editSuffix_24

theorem drop : Drop Path.region textpc%L.editCmd textpc%L.editArgument := by
  constructor
  · intro gas s;exact more (textstep%L.editCmd s)
  · change SpaceLoop exec textpc%L.editSpace textpc%L.editArgument
    space_steps more (textstep%L.editSpace) (textstep%L.editSpace_4)
      (textstep%L.editSpace_8) (textstep%L.editSpace_12)
      (textstep%L.editSpace_16) (textstep%L.editSpace_20)

def boundary (dst : Int64) : List Interactive.Entry.Test.Case :=
  [⟨.eq,0,dst⟩,⟨.eq,39,dst⟩,⟨.eq,58,dst⟩]

theorem check : Checks exec .X1 textpc%L.editArgument_24 textpc%L.editArgument
    (boundary textpc%L.undefinedLine) := by text_chain L.editArgument to L.editArgument_24

theorem endCheck : Checks exec .X1 textpc%L.editSuffix_24 textpc%L.editSuffix
    (boundary textpc%L.editTarget) := by text_chain L.editSuffix to L.editSuffix_24

theorem decision (yes no : Int64) (b : UInt8) :
    Interactive.Entry.Test.select no (CPU.widen b) (boundary yes) =
      if delimiter b then yes else no := by
  have h : ∀ b : UInt8, ((CPU.widen b == 0) || (CPU.widen b == 39) || (CPU.widen b == 58)) = true ↔
      delimiter b := by decide +kernel
  simp only [←h b,boundary,Interactive.Entry.Test.select,Interactive.Entry.Test.Case.holds,Bool.or_eq_true]
  by_cases z : (CPU.widen b == 0) = true
  · simp only [z,↓reduceIte,true_or]
  by_cases q : (CPU.widen b == 39) = true <;>
    simp only [z,q,Bool.false_eq_true,↓reduceIte,false_or,true_or]
  rfl

theorem target (h : Active w env shadow loc lines textpc%L.editTarget s m)
    (ref : Spec.LineRef) (num : s.get .X17 = .ofNat 64 (w.resolve ref)) (small : w.resolve ref ≤ 65529)
    (pending : Spec.Pending) (budget : 1153344 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (Spec.editLine .terminal (env.state w pending) loc ref))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1
  let v := s.put .X7 (s.get .X17)
  have fr : Frame s v [.X7] := Frame.refl.put (by decide)
  obtain ⟨u,last,path⟩ := reach h fr (more (textstep%Listing.L.editTarget s) (gas := 0)) k
  let error := Spec.Session.lift env (Spec.report .terminal
    {work := {w with current := w.resolve ref},pending} loc .undefinedLine)
  have spec : Spec.Session.lift env (Spec.editLine .terminal (env.state w pending) loc ref) =
      output (Interactive.Entry.Display.margin env.column)
        (((w.target (w.resolve ref)).bind List.head?).elim error (fun l =>
          Spec.Session.lift env (Spec.prefill w l))) := by
    unfold Spec.editLine
    dsimp only
    rw [show ({w with current := w.resolve ref} : Spec.Workspace).target (w.resolve ref) =
      w.target (w.resolve ref) from rfl]
    generalize (w.target (w.resolve ref)).bind List.head? = l
    cases l <;> simp only [Spec.report,Interactive.Entry.Display.start_spec,
      Spec.Session.lift,Interactive.Entry.map_output] <;> rfl
  rw [spec,path]
  refine Listing.edit last.toLive (by simp [v,get_put,num]) small env.bound last.column (by omega) error ?_
  intro _ t b g live mode number zero ge
  exact signal_undefined.showAt (d := .undefinedLine) (by decide) live
    (last.atLocation.keep mode number) zero pending ge

theorem checkEnd (h : Active w env shadow loc lines textpc%L.editSuffix s m)
    (a : Tokens xs) (cur : Cursor stop (packed xs) s)
    (ref : Spec.LineRef) (num : s.get .X17 = .ofNat 64 (w.resolve ref)) (small : w.resolve ref ≤ 65529)
    (pending : Spec.Pending) (budget : 2000007 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (if (splitArgs (unpack xs)).1 = [] then Spec.editLine .terminal (env.state w pending) loc ref
        else Spec.report .terminal (env.state w pending) loc .syntaxError))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,left,fr,_,last,path⟩ := Path.test endCheck h cur (gas := gas) (need := 2000001) budget
  rw [decision] at last
  rw [path]
  by_cases done : delimiter (head xs)
  · rw [ite_eq_left done] at last
    rw [ite_eq_left ((empty a).mpr done)]
    exact target last ref ((fr.reg _ (by decide)).trans num) small pending (by omega)
  rw [ite_eq_right done] at last
  rw [ite_eq_right (mt (empty a).mp done)]
  obtain ⟨k,rfl⟩ := splitGas g 1
  obtain ⟨b,here,step⟩ := reach last (Frame.refl (s := t) (rs := []))
    (more (gas := 0) (textstep%L.editSuffix_24 _)) k
  rw [step]
  exact here.syntaxError Repair.correction pending (by omega)

theorem arguments (h : Active w env shadow loc lines textpc%L.editArgument s m)
    (a : Tokens xs) (cur : Cursor stop (packed xs) s)
    (pending : Spec.Pending) (budget : 3000000 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (response (env.state w pending) loc (splitArgs (unpack xs)).1))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,b,v,left,_,ptr,last,path⟩ := Path.test check h cur (gas := gas) (need := 2999994) budget
  rw [decision] at last
  rw [path,response]
  by_cases none : delimiter (head xs)
  · rw [ite_eq_left none] at last
    rw [ite_eq_left ((empty a).mpr none)]
    exact signal_undefined.reportAt (d := .undefinedLine) (env.state w pending) (.inl (by decide))
      last.toLive last.atLocation env.bound last.column (by omega)
  rw [ite_eq_right none] at last
  rw [ite_eq_right (mt (empty a).mp none)]
  obtain ⟨k,t,u,next,lo,active,_,run,parsed⟩ :=
    editRef.run a last ptr (gas := g) (need := 2000007) (by omega)
  rw [run]
  rcases parsed with ⟨bad,rfl⟩|⟨ref,ys,found,small,num,after,ok,rfl⟩
  · rw [bad]
    exact signal_illegal.reportAt (d := .illegal) (env.state w pending) (.inl (by decide))
      active.toLive active.atLocation env.bound active.column (by omega)
  · rw [found]
    exact checkEnd active ok after ref num small pending lo

theorem correct (ok : CodeOK r.encoded.body) (cmd : handler (body r) = .edit)
    (live : Active w env shadow loc lines textpc%L.editCmd s m) (cur : Cursor stop (body r) s)
    (pending : Spec.Pending) (budget : Statement.reserve ≤ gas) :
    Matches (Related P) (Spec.Session.dispatch .terminal env (env.state w pending) ⟨loc,r.source.body,lines⟩)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,a⟩ := starts (k := .edit) ok cmd
  rw [Statement.physical ok,start] at cur
  change Cursor stop (keywordByte .edit :: packed xs) s at cur
  obtain ⟨g,t,u,left,_,ptr,last,path⟩ :=
    spaced drop a live cur (need := 3000000) (gas := gas) (by unfold Statement.reserve at budget;omega)
  have parsed := Statement.semantic ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators r.source.body = .keyword .edit :: unpack xs at parsed
  rw [path,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  change Matches _ (Spec.Session.lift env (Spec.execute .terminal
    (env.state w pending) ⟨loc,r.source.body,lines⟩)) _
  rw [parser (p := ⟨loc,r.source.body,lines⟩) parsed,a.source]
  exact arguments last a.rest ptr pending left

theorem direct (cmd : Statement.Direct w env shadow)
    (h : handler (body cmd.row) = .edit) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [h] at here
  exact correct cmd.ok h (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.pending cmd.enough

theorem stored (cmd : Running w env shadow)
    (h : handler (body cmd.row) = .edit) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [h] at here
  exact correct cmd.ok h here cmd.cursor (.statement cmd.positionAt) cmd.enough

end GWBasic.Proofs.Text.Control.Editing
