import GWBasic.Proofs.Text.Listing.Poll
import GWBasic.Proofs.Text.Control.Search
import GWBasic.Proofs.Interactive.Listing.Range

/-! The ordered source store and the packed program select precisely
the same inclusive interval, including reversed and absent bounds. -/

namespace GWBasic.Proofs.Text.Control.Listing

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (start first before after records)
open Interactive.Entry (Frame located get_put compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc pc' : Int64}
  {s t : CPU.State} {m u : MachineState} {n gas : Nat} {pre post : List Row} {r : Row} {P : Invariant}

variable {loc : Option Nat} {last : Nat}

open Interactive.Entry (compared_ge get_compared map_output)

open Interactive.Entry.Flow (lower upperBound range_eq)
open Spec (LineRange)

theorem interval (table : Table w shadow) (range : LineRange) :
    ∃ pre post, Position w shadow pre post ∧
      before shadow.lines (lower w range.first) = pre.map Row.encoded ∧
      after shadow.lines (lower w range.first) = post.map Row.encoded ∧
      w.range range = rows post (upperBound w range.last) := by
  obtain ⟨ls,high,low⟩ := table.rows
  let n := lower w range.first
  let pre := ls.takeWhile (·.number < n)
  let post := ls.dropWhile (·.number < n)
  have joined : pre ++ post = ls := List.takeWhile_append_dropWhile
  have pos : Position w shadow pre post := ⟨by rw [joined,high],by rw [joined,low]⟩
  have ord := table.valid.order
  rw [low,Interactive.Entry.Store.Extended.Ordered,List.pairwise_map] at ord
  have order : Interactive.Entry.Store.Ordered w.lines := by
    rw [Interactive.Entry.Store.Ordered,high,List.pairwise_map]
    exact ord
  refine ⟨pre,post,pos,?_,?_,?_⟩
  · rw [before,low,List.takeWhile_map];rfl
  · rw [after,low,List.dropWhile_map];rfl
  · rw [range_eq order,Interactive.Entry.Store.after,high,List.dropWhile_map];rfl

verify_text L.listStart .. L.listStart

theorem startRange (live : Live w env shadow textpc%L.listStart s m)
    (site : LocationAt s loc) (column : s.get .X13 = .ofNat 64 env.column)
    (range : LineRange) (lo : s.get .X7 = .ofNat 64 (lower w range.first))
    (hi : s.get .X8 = .ofNat 64 (upperBound w range.last))
    (small : lower w range.first ≤ 65529) (bound : upperBound w range.last ≤ 65529)
    (pending : Spec.Pending) (budget : 663355 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (Spec.listLines .terminal (env.state w pending) loc (w.range range)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1
  let v := s.put .X30 textpc%L.listNext
  have fr : Frame s v [.X30] := Frame.refl.put (by decide)
  have path : exec (k+1) textpc%L.listStart s = exec k textpc%L.findLine v :=
    more (textstep%L.listStart s)
  obtain ⟨b,rep,kept,_,same⟩ := Block.reaches live.here.rep
    (path.trans (Block.exit (region := region) (by decide +kernel) _ _))
  have link : CPU.returnPC v .X30 = textpc%L.listNext := by
    rw [CPU.returnPC];unfold v;rw [get_put,ite_eq_left rfl];rfl
  obtain ⟨g,t,u,left,keep,ready,base,num,run⟩ := search (live.move fr rep kept) link
    (by decide +kernel) ((fr.reg _ (by decide)).trans lo) (by omega)
    (need := 42) (gas := k) (by omega)
  obtain ⟨pre,post,p,first,rest,eq⟩ := interval live.saved.table range
  rw [first] at base
  rw [rest] at num
  rw [same,run,eq]
  have pos := site.keep (fr.reg _ (by decide)) (fr.reg _ (by decide))
  exact next ready p base num (pos.keep (keep.reg _ (by decide)) (keep.reg _ (by decide)))
    ((keep.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans column)) bound
    ((keep.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans hi)) pending left

end GWBasic.Proofs.Text.Control.Listing
