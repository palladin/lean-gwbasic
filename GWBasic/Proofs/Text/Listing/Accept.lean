import GWBasic.Proofs.Text.Listing.Live
import GWBasic.Proofs.Text.Relation

/-! EDIT returns directly to the keyboard. The captured bytes become
the initial line in both editors, with subsequent key replies unrestricted. -/

namespace GWBasic.Proofs.Text.Control.Listing

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (start first before after records)
open Interactive.Entry (Frame located get_put compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {pc pc' : Int64}
  {s t : CPU.State} {m u : MachineState} {n gas : Nat} {pre post : List Row} {r : Row} {P : Invariant}


def region : Block.Region where
  cut pc := pc == textpc%L.writeLine || pc == textpc%L.accept || pc == textpc%L.device_edit ||
    pc == textpc%L.findLine || pc == textpc%L.undefinedLine ||
    pc == textpc%L.ok || pc == textpc%L.device_listing

noncomputable abbrev exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

theorem running (cap : Capture) (gas : Nat) (m : MachineState) :
    Console.cycle .terminal gas (.running cap m) =
      advance (Console.transition .terminal ImageIndex.code ImageIndex.poll) accept State.running
        (fun t => {t with pc := offset 1}) Console.supply gas cap m := by
  unfold Console.cycle
  rw [ImageIndex.linked]
  rfl

theorem capturedAccept (live : Live w env shadow textpc%L.accept s m)
    (bs : List UInt8) (enough : 2 ≤ gas) :
    ∃ a b, Ready shadow a b ∧ Saved w env shadow a b ∧
      Console.cycle .terminal gas (.running (some bs.toArray) m) = .pure (.next (accept bs b)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨u,call,next,keep⟩ := Block.single live.here.rep
    (by change (textpc%L.accept : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%Reader.L.accept s)
  obtain ⟨b,ret,rep,kept⟩ := Block.single next
    (by change (textpc%L.device_accept : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%Reader.L.device_accept _)
  let v := s.put .X30 textpc%L.accept_4
  let a := located (CPU.returnPC v .X30) v
  have fr : Frame s v [.X30] := Frame.refl.put (by decide)
  have last := live.move fr rep (keep.trans kept)
  have work : Stored shadow a := Interactive.Entry.transfer last.stored rfl rfl
    (by change v.get .X11 = _;rw [last.limit,←program_size])
  refine ⟨a,b,⟨work,rep,last.here.base,last.here.stack,⟨_,last.here.slot⟩⟩,
    last.saved.unchanged ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,?_⟩
  rw [running,advance,call]
  dsimp only
  rw [advance,ret]
  simp

verify_text L.listEol .. L.listEol_4

theorem seed {bs : List UInt8} (ok : LineOK bs) :
    Keyboard.Represents ⟨.editing, bs⟩ (seedEditor bs) := by
  rw [seedEditor,List.take_of_length_le ok.bound]
  refine ⟨Keyboard.editingPC_eq,ok.bound,?_,Keyboard.Buffer.prefill ok.bound⟩
  change (UInt64.ofNat (1536 + bs.length)).toNat = 1536 + bs.length
  have h := ok.bound
  unfold capacity at h
  simp;omega

theorem finish (h : Printed w env shadow s pre r t u)
    (edit : t.get .X24 = 3) (budget : 4 ≤ gas) :
    let bs := r.source.text.toUTF8.data.toList.take capacity
    Matches (Related P) (Spec.Session.lift env (Spec.accept {w with current := r.number} bs))
      (Console.cycle .terminal gas (.running (some bs.toArray) u)) := by
  dsimp only
  obtain ⟨k,rfl⟩ := splitGas gas 2
  let bs := r.source.text.toUTF8.data.toList.take capacity
  have path : exec (k+2) textpc%L.listEol t =
      exec k textpc%L.accept (compared t .X24 3) := by
    rw [more (textstep%L.listEol _),more (textstep%L.listEol_4 _)]
    simp [Interactive.Entry.compared_eq,edit]
  obtain ⟨b,rep,kept,_,same⟩ := Block.reachesCaptured h.live.here.rep bs.toArray
    (path.trans (Block.exit (region := region) (by decide +kernel) k _))
  have fr : Frame t (compared t .X24 3) [] := Frame.refl.cmp
  have next := h.live.move fr rep kept
  obtain ⟨a,c,ready,saved,last⟩ := capturedAccept next bs (gas := k) (by omega)
  rw [same,last]
  exact .next (.prompt ready saved h.legal (seed h.legal))

theorem editRow (live : Live w env shadow textpc%L.writeLine s m)
    (p : Position w shadow pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (num : s.get .X5 = .ofNat 64 r.number) (edit : s.get .X24 = 3) (budget : 490004 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.prefill w r.source))
      (Console.cycle .terminal gas (.running (some #[]) m)) := by
  obtain ⟨g,t,u,left,row,eq⟩ := capture live p base num (reserve := 4) budget
  rw [eq,Spec.Session.lift,Spec.prefill,Interactive.Entry.map_output]
  exact Interactive.Entry.output_match _ (finish row ((row.preserved.reg _ (by decide)).trans edit) left)


end GWBasic.Proofs.Text.Control.Listing
