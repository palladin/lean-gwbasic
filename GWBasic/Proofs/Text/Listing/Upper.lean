import GWBasic.Proofs.Text.Listing.Checks

/-! The closing delimiter and the optional upper endpoint of LIST. -/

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

end GWBasic.Proofs.Text.Control.Bounds
