import GWBasic.Proofs.Text.Listing.Upper

/-! A lone reference selects a single row. With a hyphen the same
reference becomes the inclusive lower bound. -/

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

end GWBasic.Proofs.Text.Control.Bounds
