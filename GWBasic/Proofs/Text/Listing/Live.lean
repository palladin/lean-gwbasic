import GWBasic.Proofs.Text.Listing.Render
import GWBasic.Proofs.Text.Listing.Capture

/-! Updating the current-line marker must leave the named variable
heap, defaults, guest memory, program rows and stack save intact. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame Scratch located get_put)
open Interactive.Entry.Store.Extended
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {pc pc' : Int64}
  {s t : CPU.State} {m u : MachineState} {n : Nat} {pre post : List Row} {r : Row}

theorem Position.current (p : Position w shadow pre post) (n : Nat) :
    Position {w with current := n} {shadow with current := n} pre post :=
  ⟨p.source,p.storage⟩

theorem Live.current (before : Live w env shadow pc s m) (small : n ≤ 65529)
    (fr : Scratch 65408 s t [.X11]) (value : t.get .X9 = .ofNat 64 n)
    (rep : Block.Represents (located pc' t) u) (kept : CPU.PreservesUpper m.data u.data) :
    Live {w with current := n} env {shadow with current := n} pc' t u := by
  let a := s.put .X9 (.ofNat 64 n)
  have last := (fr.reg _ (by decide : XReg.X11 ∈ [XReg.X11])).trans before.limit
  have work := before.stored
  have first : Stored {shadow with current := n} a := by
    refine ⟨work.capacity,?_,?_,work.listing.same rfl,work.idle.same rfl,work.typed,
      fun i k => (work.values i k).same rfl⟩
    · simp [a,get_put]
    · rw [show a.get .X11 = s.get .X11 by simp [a,get_put]]
      exact work.limit
  have frame : Scratch 65408 a t [.X9,.X11] := by
    refine ⟨fun h fits => fr.low (h.same rfl) fits,?_⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · simp [a,get_put,value]
    · simp [a,get_put,last,before.limit]
  refine ⟨?_,frame.stored (by decide) first,last,rep,kept.base.trans before.here.base,
    kept.stack.trans before.here.stack,?_,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  · have valid := before.saved.table.valid
    refine ⟨⟨⟨valid.toListing,valid.size,valid.order,small,valid.plain⟩,rfl,before.saved.table.rows⟩,
      before.saved.cells,before.saved.fits,before.saved.persistent.keep (.upper kept) ?_,
      before.saved.variables.keep ?_ (kept.memory _ _ (by decide) (by decide))
        (kept.memory _ _ (by decide) (by decide))⟩
    · unfold Zero.Mapped
      rw [kept.memory _ _ (by decide) (by decide)]
      exact before.saved.persistent.scratch
    · intro i lo hi
      have singleton : bytesAt s i [s.read (.ofNat 64 i)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
      exact (bytesAt.cons.mp (fr.low singleton (by simp;omega))).1
  · rw [kept.memory _ _ (by decide) (by decide),before.here.slot]

namespace Listing

open Interactive.Entry.Scan.Extended.Listing (rowSaved render)

structure Printed (w : Spec.Workspace) (env : Spec.Environment) (shadow : Spec.Workspace)
    (s : CPU.State) (pre : List Row) (r : Row) (t : CPU.State) (u : MachineState) : Prop where
  live : Live {w with current := r.number} env {shadow with current := r.number} textpc%L.listEol t u
  preserved : Scratch 65408 s t rowSaved
  next : t.get .X4 = .ofNat 64 (address pre + (record r.encoded).length)
  legal : LineOK (r.source.text.toUTF8.data.toList.take capacity)

variable {gas reserve : Nat}

theorem write (live : Live w env shadow textpc%L.writeLine s m)
    (p : Position w shadow pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (num : s.get .X5 = .ofNat 64 r.number) (budget : reserve + 490000 ≤ gas) :
    ∃ g t u, reserve ≤ g ∧ Printed w env shadow s pre r t u ∧
      Console.cycle .terminal gas (.running none m) = output r.source.text.toUTF8.data.toList
        (Console.cycle .terminal g (.running none u)) := by
  have recAt := live.recordAt p
  obtain ⟨g,t,left,path,keep,value,idx,legal⟩ := render recAt base num budget
  have done := Block.exit (region := Interactive.Entry.Scan.Extended.region)
    (pc := textpc%L.listEol) (by decide +kernel) g t
  obtain ⟨u,rep,kept,_,eq⟩ := Block.emits live.here.rep
    (path.trans (congrArg (output _) done))
  exact ⟨g,t,u,left,⟨live.current recAt.small (keep.weaken (by decide) (by decide))
    value rep kept,keep,idx,legal⟩,eq⟩

theorem capture (live : Live w env shadow textpc%L.writeLine s m)
    (p : Position w shadow pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (num : s.get .X5 = .ofNat 64 r.number) (budget : reserve + 490000 ≤ gas) :
    ∃ g t u, reserve ≤ g ∧ Printed w env shadow s pre r t u ∧
      Console.cycle .terminal gas (.running (some #[]) m) =
        let buf := r.source.text.toUTF8.data.toList.take capacity
        output buf (Console.cycle .terminal g (.running (some buf.toArray) u)) := by
  have recAt := live.recordAt p
  obtain ⟨g,t,left,path,keep,value,idx,legal⟩ := render recAt base num budget
  have done := Block.exit (region := Interactive.Entry.Scan.Extended.region)
    (pc := textpc%L.listEol) (by decide +kernel) g t
  obtain ⟨u,rep,kept,_,eq⟩ := Block.captures live.here.rep
    (path.trans (congrArg (output _) done))
  exact ⟨g,t,u,left,⟨live.current recAt.small (keep.weaken (by decide) (by decide))
    value rep kept,keep,idx,legal⟩,eq⟩

end Listing
end GWBasic.Proofs.Text.Control
