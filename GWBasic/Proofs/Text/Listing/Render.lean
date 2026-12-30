import GWBasic.Proofs.Text.Listing.Body
import GWBasic.Proofs.Text.Control.Enter

/-! The header and body share the same record end. Listing one row
updates the current line and leaves the rest of the table untouched. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

open Core AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword)
open Flow (packed size head address size_cons head_cons)
open Text.Control (Tokens)
open Text.Record (unpack unpackToken)
open Store.Extended (CodeOK tag printable_byte)

variable {m t : CPU.State} {stop gas reserve : Nat} {xs ys : Code} {x : Token}

open Text (Row)
open Display (Printable)

verify_text L.writeLine .. L.writeLine_20

private theorem spaceMsg : Message textpc%L.writeLine_12 textpc%L.writeLine_20 [32] :=
  .byte textstep%L.writeLine_12 textstep%L.writeLine_16 (by decide +kernel) (by decide +kernel) (.done _)

abbrev headerRegs : List XReg := [.X9, .X4] ++ Display.ForListing.unsignedRegs

variable {n : Nat}

theorem header (gas : Nat) (le : n ≤ 65529) (num : m.get .X5 = .ofNat 64 n) :
    ∃ g t, gas ≤ g ∧ segment (gas+83) textpc%L.writeLine m =
      output (encoded (toString n ++ " ")) (segment g textpc%L.listBody t) ∧ Frame m t headerRegs ∧
      t.get .X9 = .ofNat 64 n ∧ t.get .X4 = m.get .X10 + 2 := by
  let a := ((m.put .X9 (m.get .X5)).put .X16 (m.get .X5)).put .X30 textpc%L.writeLine_12
  have init : Frame m a headerRegs := by unfold a; keep_registers
  have value : a.get .X16 = .ofNat 64 n := by simp [a, get_put, num]
  have ret : CPU.returnPC a .X30 = textpc%L.writeLine_12 := by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]; rfl
  have step : segment (gas+83) textpc%L.writeLine m = segment (gas+80) textpc%L.unsigned a := by
    scan_segment L.writeLine .. L.writeLine_8
    simp [a, get_put]
  obtain ⟨g, b, lo, run, fr⟩ := Display.ForListing.unsigned (gas+80) (gas+4) (by omega) (by omega) value
  rw [ret] at run
  change segment (gas+80) textpc%L.unsigned a =
    output (encoded (toString n)) (segment g textpc%L.writeLine_12 b) at run
  obtain ⟨k, rfl⟩ := splitGas g 4
  obtain ⟨c, keep, out⟩ := spaceMsg b (k+1)
  have prior : Frame a c Display.ForListing.unsignedRegs := fr.trans (keep.weaken (by decide))
  let t := c.put .X4 (c.get .X10 + 2)
  have saved : Frame m t headerRegs := (init.trans (prior.weaken (by decide))).put (by decide)
  refine ⟨k, t, by omega, ?_, saved, ?_, ?_⟩
  · have space : segment (k+4) textpc%L.writeLine_12 b = _ := out
    rw [step, run, space, more (textstep%L.writeLine_20 _), encoded_append, append_output]; rfl
  · unfold t
    rw [get_put, ite_eq_right (by decide), prior.reg _ (by decide)]
    simp [a, get_put, num]
  · unfold t
    rw [get_put, ite_eq_left rfl, prior.reg _ (by decide), init.reg _ (by decide)]


abbrev rowSaved : List XReg := [.X8,.X11,.X12,.X13,.X24]

theorem render {pre : List Row} {r : Row} (recordAt : Text.Control.RecordAt pre r m)
    (idx : m.get .X10 = .ofNat 64 (Text.Control.address pre)) (num : m.get .X5 = .ofNat 64 r.number)
    (budget : reserve + 490000 ≤ gas) :
    ∃ g t, reserve ≤ g ∧ segment gas textpc%L.writeLine m =
        output (encoded r.source.text) (segment g textpc%L.listEol t) ∧
      Scratch 65408 m t rowSaved ∧ t.get .X9 = .ofNat 64 r.number ∧
      t.get .X4 = .ofNat 64 (Text.Control.address pre + (record r.encoded).length) ∧
      LineOK ((encoded r.source.text).take capacity) := by
  obtain ⟨le,ok,_,fit,buf⟩ := recordAt
  have addr : Text.Control.address pre + (record r.encoded).length =
      Text.Control.address pre + 2 + Flow.size r.encoded.body + 1 := by
    rw [Store.Extended.record_length]
    unfold Store.Extended.body Flow.size packed
    omega
  rw [addr] at fit
  rw [record, List.append_assoc, bytesAt.append] at buf
  let e := Text.Control.address pre + 2 + Flow.size r.encoded.body
  have tape : Buffer e r.encoded.body m := by
    refine ⟨⟨ok,Text.Statement.valid r⟩,by unfold e;omega,by unfold e;omega,?_⟩
    rw [address,show e - Flow.size r.encoded.body = Text.Control.address pre + 2 from Nat.add_sub_cancel ..]
    exact buf.2
  obtain ⟨k,rfl⟩ := splitGas gas 83
  obtain ⟨g,a,lo,startLine,fr,val,ptr⟩ := header k le num
  rw [idx,show BitVec.ofNat 64 (Text.Control.address pre) + 2 = .ofNat 64 (Text.Control.address pre + 2) by
    rw [BitVec.ofNat_add (Text.Control.address pre) 2];rfl] at ptr
  have position : a.get .X4 = .ofNat 64 (address e r.encoded.body) := by
    rw [address,show e - Flow.size r.encoded.body = Text.Control.address pre + 2 from Nat.add_sub_cancel ..]
    exact ptr
  have count : Flow.weight (unpack r.encoded.body) ≤ 255 := by
    rw [Text.Record.row]
    have size := Flow.Lexical.loop_size r.text.length false (Reader.chars r.text) Spec.textKeywords
    rw [show (Reader.chars r.text).length = r.text.length by simp [Reader.chars]] at size
    exact Nat.le_trans size r.legal.bound
  have shape : Flow.Shape .code (unpack r.encoded.body) := by
    rw [Text.Record.row]
    exact (Flow.Lexical.loop _ _ _ Spec.textKeywords).shape
  obtain ⟨u,t,spare,out,keep,done,print⟩ :=
    body (gas := g) (reserve := reserve) shape (Text.Listing.after_row r) (tape.keep fr.mem) position (by omega)
  refine ⟨u,t,spare,?_,(Scratch.frame fr).trans (keep.weaken (by decide) (by decide)),
    (keep.reg _ (by decide)).trans val,?_,?_⟩
  · rw [startLine,out,←append_output,←encoded_append,Text.Listing.text]
  · rw [addr];exact done
  · rw [Text.Listing.text, encoded_append, encoded_append]
    exact (((Display.unsigned_printable r.number (by omega)).append
      (by unfold Printable; decide)).append print).line


end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
