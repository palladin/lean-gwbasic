import GWBasic.Proofs.Text.Listing.Checks
import GWBasic.Proofs.Text.Statement.Limits
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.Control.Bounds

open Path
open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas leading)
open Interactive.Entry.Flow (packed head size splitArgs begins lower split_cons split_spaces)
open Statement (Cursor Fragment handler body delimiter)
open Record (unpack)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow.Listing (respond parser readHigh readLow readTail finish minus noDash startLow)
open Spec (LineRange LineRef Code spaces)
open Spec.Parser (lineRange)
open Control.Editing (decision)
open Kraken.AArch64 (MachineState)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat} {r : Fragment} {xs ys : Code}
  {dst : Int64} {P : Invariant}

/-! The closing delimiter and the optional upper endpoint of LIST. -/

theorem launch {range : LineRange} (h : Active w env shadow loc lines textpc%L.listBegin s m)
    (a : Tokens xs) (cur : Cursor stop (packed xs) s) (limits : Endpoints w s range)
    (pending : Spec.Pending) (budget : 2000007 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (respond (env.state w pending) loc (finish range (splitArgs (unpack xs)).1)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,left,fr,_,last,path⟩ := Path.test endCheck h cur (gas := gas) (need := 2000001) budget
  rw [decision] at last
  rw [path,finish]
  by_cases done : delimiter (head xs)
  · rw [ite_eq_left done] at last
    rw [ite_eq_left ((empty a).mpr done)]
    have lim := limits.keep fr
    exact Listing.startRange last.toLive last.atLocation last.column range lim.lo lim.hi
      lim.small lim.bound pending (by omega)
  rw [ite_eq_right done] at last
  rw [ite_eq_right (mt (empty a).mp done)]
  obtain ⟨k,rfl⟩ := splitGas g 1
  obtain ⟨b,failed,step⟩ := reach last (Frame.refl (rs := []))
    (more (textstep%L.listBegin_24 t) (gas := 0)) k
  rw [step]
  exact Active.syntaxError Repair.correction failed pending (by omega)

theorem high {low : Option LineRef} (h : Active w env shadow loc lines textpc%L.rangeArgument s m)
    (a : Tokens xs) (cur : Cursor stop (packed xs) s) (limits : Endpoints w s ⟨low,none⟩)
    (pending : Spec.Pending) (budget : 2852014 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (respond (env.state w pending) loc (readHigh low (splitArgs (unpack xs)).1)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,left,fr,ptr,last,path⟩ := Path.test highCheck h cur (gas := gas) (need := 2852008) budget
  rw [decision] at last
  rw [path,readHigh]
  have lim := limits.keep fr
  by_cases done : delimiter (head xs)
  · rw [ite_eq_left done] at last
    rw [ite_eq_left ((empty a).mpr done)]
    have ready := launch (P := P) last a ptr lim pending (gas := g) (by omega)
    rw [finish,ite_eq_left ((empty a).mpr done)] at ready
    exact ready
  rw [ite_eq_right done] at last
  rw [ite_eq_right (mt (empty a).mp done)]
  obtain ⟨k,b,v,dst,lo,active,keep,run,parsed⟩ :=
    lastRef.run a last ptr (gas := g) (need := 2000008) (by omega)
  rw [run]
  rcases parsed with ⟨bad,rfl⟩|⟨ref,ys,found,small,num,after,ok,rfl⟩
  · rw [bad]
    exact Active.syntaxError Repair.correction active pending (by omega)
  · rw [found]
    obtain ⟨j,rfl⟩ := splitGas k 1
    let x := b.put .X8 (b.get .X17)
    have frame : Frame b x [.X8] := Frame.refl.put (by decide)
    obtain ⟨y,ready,step⟩ := reach active frame (more (textstep%L.rangeLast b) (gas := 0)) j
    have result : Endpoints w x ⟨low,some ref⟩ :=
      ⟨(frame.reg _ (by decide)).trans ((keep _ (by decide)).trans lim.lo),
       (show x.get .X8 = b.get .X17 by simp [x,get_put]).trans num,lim.small,small⟩
    rw [step]
    exact launch ready ok (Reference.keep after frame) result pending (by omega)

theorem range {low : Option LineRef} (h : Active w env shadow loc lines textpc%L.listRange s m)
    (a : Tokens (.char '-' :: xs)) (cur : Cursor stop (45 :: packed xs) s)
    (limits : Endpoints w s ⟨low,none⟩) (pending : Spec.Pending) (budget : 3245235 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (respond (env.state w pending) loc (readHigh low (spaces (splitArgs (unpack xs)).1))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,left,fr,ptr,last,path⟩ :=
    spaced dash a.tail h cur (need := 2852014) (gas := gas) budget
  have result := high (P := P) last a.tail.rest ptr (limits.keep fr) pending left
  rw [←a.tail.source,split_spaces] at result
  rw [path]
  exact result

/-! A lone reference selects a single row. With a hyphen the same
reference becomes the inclusive lower bound. -/

theorem tail (h : Active w env shadow loc lines textpc%L.listFirst s m)
    (a : Tokens xs) (cur : Cursor stop (packed xs) s)
    (ref : LineRef) (small : w.resolve ref ≤ 65529)
    (num : s.get .X17 = .ofNat 64 (w.resolve ref)) (maxVal : s.get .X8 = 65529)
    (pending : Spec.Pending) (budget : 3245238 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (respond (env.state w pending) loc (readTail (some ref) (splitArgs (unpack xs)).1)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1
  let v := s.put .X7 (s.get .X17)
  have init : Frame s v [.X7] := Frame.refl.put (by decide)
  obtain ⟨b,ready,step⟩ := reach h init (more (textstep%L.listFirst s) (gas := 0)) k
  obtain ⟨g,t,u,left,fr,ptr,last,path⟩ := Path.test middleDash ready (Reference.keep cur init)
    (gas := k) (need := 3245235) (by change 3245235+2 ≤ k;omega)
  have lo : t.get .X7 = .ofNat 64 (w.resolve ref) := by
    rw [fr.reg _ (by decide)];simp [v,get_put,num]
  rw [step,path]
  rw [selectDash] at last
  by_cases sep : head xs = 45
  · rw [ite_eq_left sep] at last
    obtain ⟨ys,eq⟩ := symbol a sep
    subst xs
    have lim : Endpoints w t ⟨some ref,none⟩ := ⟨lo,
      (fr.reg _ (by decide)).trans ((init.reg _ (by decide)).trans maxVal),small,Nat.le_refl _⟩
    change Matches _ (Spec.Session.lift env
      (respond _ loc (readTail _ (splitArgs (.char '-' :: unpack ys)).1))) _
    rw [split_cons _ (by decide) (by decide) (by decide)]
    exact range last a ptr lim pending left
  rw [ite_eq_right sep] at last
  have no : ¬begins (.char '-') (splitArgs (unpack xs)).1 := mt (a.begins 45).mpr sep
  rw [noDash no]
  obtain ⟨j,rfl⟩ := splitGas g 2
  let x := t.put .X8 (t.get .X7)
  have keep : Frame t x [.X8] := Frame.refl.put (by decide)
  have go : exec 2 textpc%L.listFirst_12 t = exec 0 textpc%L.listBegin x := by
    rw [more (textstep%L.listFirst_12 t),more (textstep%L.listFirst_16 _)]
  obtain ⟨y,active,eq⟩ := reach last keep go j
  have lim : Endpoints w x ⟨some ref,some ref⟩ :=
    ⟨(keep.reg _ (by decide)).trans lo,(show x.get .X8 = t.get .X7 by simp [x,get_put]).trans lo,
      small,small⟩
  rw [eq]
  exact launch active a (Reference.keep ptr keep) lim pending (by omega)

theorem low (h : Active w env shadow loc lines textpc%L.listArgument_40 s m)
    (a : Tokens xs) (cur : Cursor stop (packed xs) s) (maxVal : s.get .X8 = 65529)
    (pending : Spec.Pending) (budget : 4097238 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (respond (env.state w pending) loc (readLow (splitArgs (unpack xs)).1)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,b,v,dst,lo,active,keep,run,parsed⟩ :=
    firstRef.run a h cur (gas := gas) (need := 3245238) budget
  rw [run,readLow]
  rcases parsed with ⟨bad,rfl⟩|⟨ref,ys,found,small,num,after,ok,rfl⟩
  · rw [bad]
    exact Active.syntaxError Repair.correction active pending (by omega)
  · rw [found]
    exact tail active ok after ref small num ((keep _ (by decide)).trans maxVal) pending lo

/-! LIST in a direct command or in a stored program. -/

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

private theorem handles : Statement.Handler.Correct .list P :=
  fun cmd eq _ a cur _ => correct cmd.ok eq a cur cmd.pending

theorem direct (cmd : Statement.Direct w env shadow)
    (h : handler (body cmd.row) = .list) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle h handles

theorem stored (cmd : Running w env shadow)
    (h : handler (body cmd.row) = .list) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle h handles

end GWBasic.Proofs.Text.Control.Bounds
