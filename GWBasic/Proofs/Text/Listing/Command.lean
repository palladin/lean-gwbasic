import GWBasic.Proofs.Text.Listing.Lower
import GWBasic.Proofs.Text.Statement.Limits

/-! LIST in a direct command or in a stored program. -/

namespace GWBasic.Proofs.Text.Control.Bounds

open Path
open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas SpaceLoop leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (lower upperBound split_cons split_spaces)
open Interactive.Entry.Flow.Listing (respond parser readHigh readLow readTail finish minus noDash startLow)
open Spec (LineRange LineRef)
open Spec.Parser (lineRange lineRef)
open Control.Editing (boundary decision)
open Interactive.Entry.Test (Checks)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {r : Fragment} {xs ys : Code} {pc dst : Int64} {P : Invariant}

theorem arguments (h : Active w env shadow loc lines textpc%L.listArgument s m)
    (a : Tokens xs) (cur : Cursor stop (packed xs) s)
    (pending : Spec.Pending) (budget : 4097248 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (respond (env.state w pending) loc (lineRange (splitArgs (unpack xs)).1)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  let v := (s.put .X7 0).put .X8 65529
  have init : Frame s v [.X7,.X8] := by unfold v;keep_registers
  have setup : exec 2 textpc%L.listArgument s = exec 0 textpc%L.listArgument_8 v := by
    rw [more (textstep%L.listArgument s),more (textstep%L.listArgument_4 _)]
  obtain ⟨b,ready,step⟩ := reach h init setup k
  obtain ⟨g,t,u,left,fr,ptr,last,path⟩ := Path.test emptyCheck ready (Reference.keep cur init)
    (gas := k) (need := 4097240) (by change 4097240+6 ≤ k;omega)
  have lim : Endpoints w t {} := by
    refine ⟨?_,?_,Nat.zero_le _,Nat.le_refl _⟩
    · rw [fr.reg _ (by decide)];simp [v,get_put];rfl
    · rw [fr.reg _ (by decide)];simp [v,get_put];rfl
  rw [step,path]
  rw [decision] at last
  by_cases done : delimiter (head xs)
  · rw [ite_eq_left done] at last
    have result := launch (P := P) last a ptr lim pending (gas := g) (by omega)
    rw [finish,(empty a).mpr done,ite_eq_left rfl] at result
    rw [(empty a).mpr done]
    exact result
  rw [ite_eq_right done] at last
  obtain ⟨j,x,y,lo,keep,after,active,run⟩ :=
    Path.test leadingDash last ptr (gas := g) (need := 4097238) left
  rw [run]
  rw [selectDash] at active
  have limits := lim.keep keep
  by_cases sep : head xs = 45
  · rw [ite_eq_left sep] at active
    obtain ⟨ys,eq⟩ := symbol a sep
    subst xs
    change Matches _ (Spec.Session.lift env
      (respond _ loc (lineRange (splitArgs (.char '-' :: unpack ys)).1))) _
    rw [split_cons _ (by decide) (by decide) (by decide),minus]
    exact range active a after limits pending (by omega)
  rw [ite_eq_right sep] at active
  have no : ¬begins (.char '-') (splitArgs (unpack xs)).1 := mt (a.begins 45).mpr sep
  rw [startLow (mt (empty a).mp done) no]
  exact low active a after limits.hi pending lo

theorem correct (ok : CodeOK r.encoded.body) (cmd : handler (body r) = .list)
    (live : Active w env shadow loc lines textpc%L.list s m) (cur : Cursor stop (body r) s)
    (pending : Spec.Pending) (budget : Statement.reserve ≤ gas) :
    Matches (Related P) (Spec.Session.dispatch .terminal env (env.state w pending) ⟨loc,r.source.body,lines⟩)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,a⟩ := starts (k := .list) ok cmd
  have size := Statement.body_bound r
  rw [Statement.physical ok,start] at cur size
  change Cursor stop (keywordByte .list :: packed xs) s at cur
  change (keywordByte .list :: packed xs).length ≤ 1275 at size
  rw [List.length_cons] at size
  have le := Interactive.Entry.leading_le (packed xs)
  obtain ⟨t,fr,ptr,step⟩ := drop.run cur 0
  rw [a.bytes] at ptr
  unfold Statement.reserve at budget
  obtain ⟨g,rfl⟩ := splitGas gas (0+4+leading (packed xs)*6+1)
  obtain ⟨u,last,path⟩ := reach live fr step g
  have left : 4097248 ≤ g := by omega
  have parsed := Statement.semantic ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators r.source.body = .keyword .list :: unpack xs at parsed
  rw [path,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  change Matches _ (Spec.Session.lift env (Spec.execute .terminal
    (env.state w pending) ⟨loc,r.source.body,lines⟩)) _
  rw [parser (p := ⟨loc,r.source.body,lines⟩) parsed,a.source]
  exact arguments last a.rest ptr pending left

theorem direct (cmd : Statement.Direct w env shadow)
    (h : handler (body cmd.row) = .list) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [h] at here
  exact correct cmd.ok h (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.pending cmd.enough

theorem stored (cmd : Running w env shadow)
    (h : handler (body cmd.row) = .list) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [h] at here
  exact correct cmd.ok h here cmd.cursor (.statement cmd.positionAt) cmd.enough

end GWBasic.Proofs.Text.Control.Bounds
