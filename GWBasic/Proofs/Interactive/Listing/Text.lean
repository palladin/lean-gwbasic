import GWBasic.Proofs.Interactive.Listing.Tag

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)
open Spec (Keyword Token)
open Display (Printable)
open Store (tag CodeOK)

namespace Listing

verify_pc 6164
verify_pc 6192
verify_pc 6876 .. 6884

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

variable {reserve : Nat}

theorem keyword {k : Keyword} (buf : Buffer stop xs m) (upper : Lexical.notLower xs)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen (keywordByte k))
    (budget : reserve + 79 ≤ gas) :
    Written m xs stop reserve (text (.keyword k) xs) (segment gas 6196 m) := by
  obtain ⟨j, rfl⟩ := splitGas gas 51
  obtain ⟨g, a, lo, run, fr⟩ := writeName j val
  obtain ⟨v, rfl⟩ := splitGas g 28
  obtain ⟨u, t, left, spacing, keep⟩ :=
    afterName (buf.keep fr.mem) upper ((fr.reg _ (by decide)).trans pos) v
  have full := (fr.weaken (by decide)).trans keep
  have ok : Printable (encoded (extra xs)) := by
    unfold extra; split <;> unfold Printable <;> decide +kernel
  refine ⟨u, t, by omega, ?_, Scratch.frame full, (full.reg _ (by decide)).trans pos, ?_⟩
  · rw [run, spacing, text, encoded_append, Trace.append]
  · rw [text, encoded_append]; exact (spelling_ok _).append ok

theorem character {c : Char} (char : Store.Printable c)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen c.toNat.toUInt8)
    (budget : reserve + 36 ≤ gas) :
    Written m xs stop reserve (text (.char c) xs) (segment gas 6196 m) := by
  obtain ⟨j, rfl⟩ := splitGas gas 32
  obtain ⟨g, a, left, fr, test⟩ := testNames.runSegment m j
  rw [val, charPC _ (by rw [Store.printable_byte char]; exact char.2)] at test
  obtain ⟨k, rfl⟩ := splitGas g 4
  let t := (a.put .X0 (a.get .X1)).put .X30 6884
  have keep : Frame m t [.X0, .X30] := by
    exact ((fr.weaken (by decide)).put (by decide)).put (by decide)
  have link : CPU.returnPC t .X30 = 6884 := by unfold CPU.returnPC t; rw [get_put, ite_eq_left rfl]; rfl
  have out : CPU.byte (t.get .X0) = c.toNat.toUInt8 := by
    simp [t, get_put, fr.reg .X1 (by decide), val, CPU.byte, CPU.widen]
  have code : segment (j+32) 6196 m = segment (k+4) 6876 a := test
  refine ⟨k, t, by omega, ?_, Scratch.frame keep, (keep.reg _ (by decide)).trans pos, ?_⟩
  · rw [code, internal (at6876 _), internal (at6880 _), text, Display.singleton char.2]
    change segment (k+2) 12088 t = _
    rw [segment_put, link, out, internal (at6884 _)]; rfl
  · rw [text, Display.singleton char.2]
    simp [Printable, Store.printable_byte char]; exact char

private theorem hexMsg : Message 6148 6164 [38, 72] := by emit_bytes
private theorem octalMsg : Message 6176 6192 [38, 79] := by emit_bytes

private theorem baseText {pc dst : Int64} {str : String} (msg : Message pc dst (encoded str))
    (len : (encoded str).length = 2) (ok : Printable (encoded str))
    (back : ∀ gas s, segment (gas+1) dst s = segment gas 6096 s)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (budget : reserve + 7 ≤ gas) :
    Written m xs stop reserve str (segment gas pc m) := by
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+1+3*(encoded str).length := ⟨gas-7, by omega⟩
  obtain ⟨t, keep, run⟩ := msg.segment m (j+1)
  exact ⟨j, t, by omega, run.trans (by rw [back]), Scratch.frame keep, (keep.reg _ (by decide)).trans pos, ok⟩

theorem hex (pos : m.get .X4 = .ofNat 64 (address stop xs)) (budget : reserve + 7 ≤ gas) :
    Written m xs stop reserve "&H" (segment gas 6148 m) :=
  baseText hexMsg rfl (by unfold Printable; decide) (fun _ s => internal (at6164 s)) pos budget

theorem octal (pos : m.get .X4 = .ofNat 64 (address stop xs)) (budget : reserve + 7 ≤ gas) :
    Written m xs stop reserve "&O" (segment gas 6176 m) :=
  baseText octalMsg rfl (by unfold Printable; decide) (fun _ s => internal (at6192 s)) pos budget

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
