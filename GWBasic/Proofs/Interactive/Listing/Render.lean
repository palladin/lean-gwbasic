import GWBasic.Proofs.Interactive.Listing.Body

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)
open Spec (Keyword Token)
open Display (Printable)
open Store (tag CodeOK)

namespace Listing

verify_pc L.writeLine .. L.writeLine_8
verify_pc L.writeLine_20

private theorem spaceMsg : Message pc%L.writeLine_12 pc%L.writeLine_20 [32] := by emit_bytes

abbrev headerRegs : List XReg := [.X9, .X4] ++ Display.unsignedRegs

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

theorem header (gas : Nat) (le : n ≤ 65529) (num : m.get .X5 = .ofNat 64 n) :
    ∃ g t, gas ≤ g ∧ segment (gas+83) pc%L.writeLine m =
      Trace.emit (encoded (toString n ++ " ")) (segment g pc%L.listBody t) ∧ Frame m t headerRegs ∧
      t.get .X9 = .ofNat 64 n ∧ t.get .X4 = m.get .X10 + 2 := by
  let a := ((m.put .X9 (m.get .X5)).put .X16 (m.get .X5)).put .X30 pc%L.writeLine_12
  have init : Frame m a headerRegs := by unfold a; keep_registers
  have value : a.get .X16 = .ofNat 64 n := by simp [a, get_put, num]
  have ret : CPU.returnPC a .X30 = pc%L.writeLine_12 := by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]; rfl
  have step : segment (gas+83) pc%L.writeLine m = segment (gas+80) pc%L.unsigned a := by
    segment_pc L.writeLine .. L.writeLine_8
    simp [a, get_put]
  obtain ⟨g, b, lo, run, fr⟩ := Display.unsigned (gas+80) (gas+4) (by omega) (by omega) value
  rw [ret] at run
  obtain ⟨k, rfl⟩ := splitGas g 4
  obtain ⟨c, keep, out⟩ := spaceMsg.segment b (k+1)
  have prior : Frame a c Display.unsignedRegs := fr.trans (keep.weaken (by decide))
  let t := c.put .X4 (c.get .X10 + 2)
  have saved : Frame m t headerRegs := (init.trans (prior.weaken (by decide))).put (by decide)
  refine ⟨k, t, by omega, ?_, saved, ?_, ?_⟩
  · have space : segment (k+4) pc%L.writeLine_12 b = _ := out
    rw [step, run, space, internal (step%L.writeLine_20 _), encoded_append, Trace.append]; rfl
  · unfold t
    rw [get_put, ite_eq_right (by decide), prior.reg _ (by decide)]
    simp [a, get_put, num]
  · unfold t
    rw [get_put, ite_eq_left rfl, prior.reg _ (by decide), init.reg _ (by decide)]

private theorem recordAt {w : Workspace} {pre post : List Line} {l : Line} (mem : Stored w m)
    (split : w.lines = pre ++ l :: post) :
    start pre + (record l).length ≤ 61324 ∧ bytesAt m (start pre) (record l) := by
  have layout : w.lines.flatMap record = records pre ++ (record l ++ records post) := by
    rw [split, List.flatMap_append]; rfl
  have size := mem.capacity
  rw [← program_size, layout, List.length_append, List.length_append] at size
  have buf := mem.listing
  rw [layout, bytesAt.append] at buf
  exact ⟨by unfold start; omega, (bytesAt.append.mp buf.2).1⟩

theorem render (numbers : Numbers) : Render := by
  intro w m pre l post gas valid mem split idx num limit enough
  obtain ⟨fit, buf⟩ := recordAt mem split
  have member : l ∈ w.lines := by rw [split]; simp
  have src := valid.source l member
  have le := valid.number l member
  have size := valid.size l member
  have base : 1024 ≤ start pre := Nat.le_add_right _ _
  have addr : start pre + (record l).length = start pre + 2 + Flow.size l.body + 1 := by
    rw [Store.record_length]; unfold Store.body Flow.size packed; omega
  rw [addr] at fit
  rw [record, List.append_assoc, bytesAt.append] at buf
  have tape := Buffer.atStart (Store.source_ok src) size (by omega : 1024 ≤ start pre + 2)
    (by omega) buf.2 (.inl (by omega))
  obtain ⟨k, rfl⟩ := splitGas gas 83
  obtain ⟨g, a, lo, startLine, fr, val, ptr⟩ := header k le num
  rw [idx, show BitVec.ofNat 64 (start pre) + 2 = .ofNat 64 (start pre + 2) by
    rw [BitVec.ofNat_add (start pre) 2]; rfl] at ptr
  have position : a.get .X4 = .ofNat 64 (address (start pre+2+Flow.size l.body) l.body) := by
    rw [address, Nat.add_sub_cancel]; exact ptr
  have count := sourceWeight src
  unfold capacity at count
  obtain ⟨u, t, spare, out, saved, done, ok⟩ := body (gas := g) (reserve := 80) numbers
    (sourceShape src) (tape.keep fr.mem) position (by omega)
  have kept := currentStored mem val ((fr.reg _ (by decide)).trans limit) fr.mem
  have text : l.text = (toString l.number ++ " ") ++ Spec.expand l.body := by
    simp [Spec.Line.text, valid.plain _ member, String.append_assoc]; rfl
  refine ⟨u, t, spare, ?_, saved.stored (by decide) kept, ?_, ?_, ?_, ?_⟩
  · rw [startLine, out, ← Trace.append, ← encoded_append, text]
  · intro r hr
    have ne : ∀ q ∈ rowSaved, q ∉ headerRegs := by decide
    exact (saved.reg _ (List.mem_cons_of_mem _ hr)).trans (fr.reg r (ne _ hr))
  · rw [addr]; exact done
  · rw [text, encoded_append, encoded_append]
    exact ((Display.unsigned_printable _ (by omega)).append (by unfold Printable; decide) |>.append ok).line

  · intro fs frames
    exact (frames.same fr.mem).preserve fun buf window => saved.low buf (by omega)

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
