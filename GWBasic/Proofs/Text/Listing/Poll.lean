import GWBasic.Proofs.Text.Listing.Gate
import GWBasic.Proofs.Text.Control.Notice
import GWBasic.Proofs.Text.Control.Transfer

/-! The two branches at a listing poll synchronize on the next cycle.
An interrupted listing reports the location of LIST itself. -/

namespace GWBasic.Proofs.Text.Control.Listing

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (start first before after records)
open Interactive.Entry (Frame located get_put compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc pc' : Int64}
  {s t : CPU.State} {m u : MachineState} {n gas : Nat} {pre post : List Row} {r : Row} {P : Invariant}

variable {loc : Option Nat} {last : Nat}

open Interactive.Entry (compared_ge get_compared map_output)

verify_text L.device_listing .. L.device_listing

theorem normal (site : LocationAt s loc) : s.get .X24 ≠ 2#64 ∧ s.get .X24 ≠ 3 := by
  cases site with
  | direct mode => rw [mode];decide
  | stored mode _ _ => rw [mode];decide

theorem poll (live : Live w env shadow textpc%L.listNext s m)
    (p : Position w shadow pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (num : s.get .X5 = .ofNat 64 r.number) (site : LocationAt s loc) (column : s.get .X13 = .ofNat 64 env.column)
    (bound : last ≤ 65529) (hi : s.get .X8 = .ofNat 64 last) (le : r.number ≤ last)
    (budget : 8 ≤ gas) :
    ∃ b, Console.cycle .terminal gas (.running none m) = Statement.checked b ∧
      Suspended (waiting w env loc (r.source :: rows post last)) b ∧
      Suspended (breaking w env loc) (Statement.interrupt b) := by
  obtain ⟨k,rfl⟩ := splitGas gas 8
  have cmp : s.get .X5 ≤ s.get .X8 := by
    rw [num,hi,Interactive.Entry.Store.ofNat_ge (by omega) (by omega)]
    exact le
  obtain ⟨v,fr,path⟩ := gate (within live p base) cmp (k+2)
  rw [ite_eq_right (normal site).2,more (textstep%L.listNext_24 v)] at path
  obtain ⟨a,rep,kept,_,same⟩ := Block.reaches live.here.rep
    (path.trans (Block.exit (region := region) (by decide +kernel) _ _))
  let t := v.put .X30 textpc%L.writeLine
  have link : CPU.returnPC t .X30 = textpc%L.writeLine := by
    rw [CPU.returnPC];unfold t;rw [get_put,ite_eq_left rfl];rfl
  have step := textstep%L.device_listing t
  rw [link] at step
  obtain ⟨b,ret,atReturn,upper⟩ := Block.single rep
    (by change (textpc%L.device_listing : Int64) ≠ ImageIndex.pollPC;decide +kernel) step
  have keep : Frame s t [.X30] := (fr.weaken (by decide)).put (by decide)
  have ready := live.move keep atReturn (kept.trans upper)
  have onBreak := ready.move (Frame.refl (rs := [])) (Statement.interrupted atReturn)
    (CPU.PreservesUpper.refl _)
  have pos := site.keep (keep.reg _ (by decide)) (keep.reg _ (by decide))
  have col := (keep.reg _ (by decide)).trans column
  refine ⟨b,?_,.next ready p ((keep.reg _ (by decide)).trans base)
    ((keep.reg _ (by decide)).trans num) pos col bound ((keep.reg _ (by decide)).trans hi),
    .stop onBreak pos col⟩
  rw [same,running,advance,ret]
  rfl

theorem break_correct (live : Live w env shadow textpc%L.Linterrupt s m)
    (site : LocationAt s loc) (column : s.get .X13 = .ofNat 64 env.column) :
    Matches (Related P) (Spec.Session.transition .terminal (breaking w env loc))
      (Console.cycle .terminal Console.statementSlice (.running none m)) := by
  obtain ⟨u,rep,upper,path⟩ := Statement.on_break live.here.rep (Console.statementSlice-1)
  have reached := live.move (Frame.refl (rs := [])) rep upper
  change Matches _ _ (Console.cycle .terminal (Console.statementSlice-1+1) (.running none m))
  rw [show Spec.Session.transition .terminal (breaking w env loc) = _ from breakSpec w env loc,path]
  exact signal_break.reportAt (d:=.stopped) (env.state w (.interrupted loc))
    (.inl (by decide)) reached site env.bound column (by decide)

theorem finishRange {k : Nat} (live : Live w env shadow pc s m)
    (site : LocationAt s loc) (column : s.get .X13 = .ofNat 64 env.column)
    (fr : Frame s t []) (path : exec gas pc s = exec k textpc%L.ok t)
    (pending : Spec.Pending) (budget : 38 ≤ k) :
    Matches (Related P) (Spec.Session.lift env
      (Spec.listLines .terminal (env.state w pending) loc []))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨b,rep,kept,_,same⟩ := Block.reaches live.here.rep
    (path.trans (Block.exit (region := region) (by decide +kernel) _ _))
  have pos := site.keep (fr.reg _ (by decide)) (fr.reg _ (by decide))
  rw [same]
  exact (promptAt env (live.move fr rep kept) ((fr.reg _ (by decide)).trans column) (normal pos).1 budget).matches

theorem next (live : Live w env shadow textpc%L.listNext s m)
    (p : Position w shadow pre post) (base : s.get .X10 = .ofNat 64 (address pre))
    (num : s.get .X5 = .ofNat 64 (first (post.map Row.encoded))) (site : LocationAt s loc)
    (column : s.get .X13 = .ofNat 64 env.column) (bound : last ≤ 65529) (hi : s.get .X8 = .ofNat 64 last)
    (pending : Spec.Pending) (budget : 42 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (Spec.listLines .terminal (env.state w pending) loc (rows post last)))
      (Console.cycle .terminal gas (.running none m)) := by
  cases post with
  | nil =>
    obtain ⟨k,rfl⟩ := splitGas gas 2
    have lim := (live.suffix p).1
    have eq : s.get .X11 = s.get .X10 := by rw [lim,base];rfl
    have path : exec (k+2) textpc%L.listNext s = exec k textpc%L.ok (compared s .X10 (s.get .X11)) := by
      rw [more (textstep%L.listNext _),BitVec.shiftLeft_zero,more (textstep%L.listNext_4 _),compared_ge,
        ite_eq_left (by simp [eq])]
    exact finishRange live site column Frame.refl.cmp path pending (by omega)
  | cons r post =>
    change s.get .X5 = .ofNat 64 r.number at num
    have take : rows (r::post) last =
        if r.number ≤ last then r.source :: rows post last else [] := by
      simp only [rows,List.map_cons,List.takeWhile_cons,decide_eq_true_eq];rfl
    rw [take]
    split
    · rename_i le
      obtain ⟨b,path,cont,stop⟩ := poll (env:=env) live p base num site column bound hi le (by omega : 8 ≤ gas)
      rw [path]
      apply Matches.request
      intro answer
      cases answer
      · exact .next (.listing cont)
      · exact .next (.listing stop)
    · rename_i gt
      obtain ⟨k,rfl⟩ := splitGas gas 4
      have small := (live.recordAt p).small
      have cmp : ¬s.get .X5 ≤ s.get .X8 := by
        rw [num,hi,Interactive.Entry.Store.ofNat_ge (by omega) (by omega)]
        exact gt
      let v := compared (compared s .X10 (s.get .X11)) .X8 (s.get .X5)
      have path : exec (k+4) textpc%L.listNext s = exec k textpc%L.ok v := by
        rw [more (textstep%L.listNext _),BitVec.shiftLeft_zero,more (textstep%L.listNext_4 _),
          compared_ge,ite_eq_right (by simpa using within live p base),more (textstep%L.listNext_8 _),
          BitVec.shiftLeft_zero,more (textstep%L.listNext_12 _),compared_ge,get_compared,get_compared,
          ite_eq_left (by simp [cmp])]
      exact finishRange live site column Frame.refl.cmp.cmp path pending (by omega)

end GWBasic.Proofs.Text.Control.Listing
