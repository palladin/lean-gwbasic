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

verify_pc L.listBody_68
verify_pc L.tryOctal_24
verify_pc L.list_after_MOD .. L.listChar_8

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

variable {reserve : Nat}

theorem keyword {k : Keyword} (buf : Buffer stop xs m) (upper : Lexical.notLower xs)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen (keywordByte k))
    (budget : reserve + 101 ≤ gas) :
    Written m xs stop reserve (text (.keyword k) xs) (segment gas pc%L.listToken m) := by
  obtain ⟨j, rfl⟩ := splitGas gas 73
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

private theorem elseTag (ok : CodeOK xs) :
    (CPU.widen (head xs) == 161) = (xs.head? == some (.keyword .otherwise)) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [head_cons]
    cases x with
    | numeric v => cases v <;> rfl
    | keyword k => rw [List.head?_cons]; cases k <;> decide +kernel
    | char c =>
      have test : ∀ b : UInt8, b.toNat ≤ 126 → (CPU.widen b == 161) = false := by decide +kernel
      have h := ok c (by simp)
      exact test c.toNat.toUInt8 (by rw [Store.printable_byte h]; exact h.2)
    | _ => rfl

private theorem putChar {c : Char} (char : Store.Printable c)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen c.toNat.toUInt8)
    (budget : reserve + 4 ≤ gas) :
    Written m xs stop reserve (String.singleton c) (segment gas pc%L.listChar m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 4
  let t := (m.put .X0 (m.get .X1)).put .X30 pc%L.listChar_8
  have keep : Frame m t [.X0, .X30] := (Frame.refl.put (by decide)).put (by decide)
  have link : CPU.returnPC t .X30 = pc%L.listChar_8 := by
    unfold CPU.returnPC t; rw [get_put, ite_eq_left rfl]; rfl
  have out : CPU.byte (t.get .X0) = c.toNat.toUInt8 := by
    simp [t, get_put, val, CPU.byte, CPU.widen]
  refine ⟨k, t, by omega, ?_, Scratch.frame keep, (keep.reg _ (by decide)).trans pos, ?_⟩
  · rw [internal (step%L.listChar _), internal (step%L.listChar_4 _), Display.singleton char.2]
    change segment (k+2) pc%L.device_put t = _
    rw [segment_put, link, out, internal (step%L.listChar_8 _)]; rfl
  · rw [Display.singleton char.2]
    simp [Printable, Store.printable_byte char]; exact char

theorem character {c : Char} (buf : Buffer stop xs m) (char : Store.Printable c)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen c.toNat.toUInt8)
    (budget : reserve + 64 ≤ gas) :
    Written m xs stop reserve (text (.char c) xs) (segment gas pc%L.listToken m) := by
  obtain ⟨j, rfl⟩ := splitGas gas 54
  obtain ⟨g, a, left, fr, test⟩ := testNames.runSegment m j
  rw [val, charPC _ (by rw [Store.printable_byte char]; exact char.2)] at test
  obtain ⟨k, rfl⟩ := splitGas g 2
  have code : segment (j+54) pc%L.listToken m = segment (k+2) pc%L.list_after_MOD a := test
  rw [code, internal (step%L.list_after_MOD _), internal (step%L.list_after_MOD_4 _), text]
  let b := compared a .X1 58
  have plain {t : CPU.State} {u} (kept : Frame m t [.X0, .X27]) (le : reserve + 4 ≤ u) :
      Written m xs stop reserve (String.singleton c) (segment u pc%L.listChar t) := by
    obtain ⟨r, v, lo, run, mem, here, ok⟩ := putChar char ((kept.reg _ (by decide)).trans pos)
      ((kept.reg _ (by decide)).trans val) le
    exact ⟨r, v, lo, run, (Scratch.frame kept).trans mem, here, ok⟩
  have colon : b.equal = true ↔ c = ':' := by
    change (a.get .X1 == 58) = true ↔ _
    rw [fr.reg _ (by decide), val, beq_iff_eq, ← BitVec.toNat_inj]
    have fit : c.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt char.2 (by decide)
    simp [CPU.widen, Store.printable_byte char, Nat.mod_eq_of_lt fit]
    exact ⟨fun h => by rw [← Char.ofNat_toNat c, h], fun h => h ▸ rfl⟩
  by_cases isColon : c = ':'
  · subst c
    have same : b.equal = true := colon.mpr rfl
    obtain ⟨u, rfl⟩ := splitGas k 4
    rw [ite_eq_right (show ¬(!b.equal) = true by rw [same]; decide)]
    let p := mask (b.get .X4)
    let t := compared ((b.put .X27 p).put .X0 (CPU.widen (b.read p))) .X0 161
    have kept : Frame m t [.X0, .X27] :=
      ((((fr.weaken (by decide)).cmp).put (by decide)).put (by decide)).cmp
    have eq : t.equal = (xs.head? == some (.keyword .otherwise)) := by
      have ptr : p = .ofNat 64 (address stop xs) := by
        unfold p b
        rw [get_compared, fr.reg _ (by decide), pos, small_mask buf.fits]
      have read : b.read p = head xs := by rw [ptr]; exact (buf.keep fr.mem).read
      simp only [t, compared_eq, get_put, ite_true, read, elseTag buf.ok]
    rw [internal (step%L.list_after_MOD_8 _), internal (step%L.list_after_MOD_12 _),
      get_put, ite_eq_left rfl, read_put, internal (step%L.list_after_MOD_16 _),
      internal (step%L.list_after_MOD_20 _)]
    change Written _ _ _ _ (if true && _ then _ else _)
      (segment u (if t.equal then pc%L.listBody else pc%L.listChar) t)
    rw [eq, Bool.true_and]
    split
    · exact ⟨u, t, by omega, rfl, Scratch.frame kept, (kept.reg _ (by decide)).trans pos, by unfold Printable; decide⟩
    · exact plain kept (by omega)
  · have ne : (!b.equal) = true := by simp [← Bool.not_eq_true, colon, isColon]
    rw [ite_eq_left ne, beq_eq_false_iff_ne.mpr isColon, Bool.false_and, ite_eq_right (by decide)]
    exact plain ((fr.weaken (by decide)).cmp) (by omega)

private theorem hexMsg : Message pc%L.listBody_52 pc%L.listBody_68 [38, 72] := by emit_bytes
private theorem octalMsg : Message pc%L.tryOctal_8 pc%L.tryOctal_24 [38, 79] := by emit_bytes

private theorem baseText {pc dst : Int64} {str : String} (msg : Message pc dst (encoded str))
    (len : (encoded str).length = 2) (ok : Printable (encoded str))
    (back : ∀ gas s, segment (gas+1) dst s = segment gas pc%L.listBody s)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (budget : reserve + 7 ≤ gas) :
    Written m xs stop reserve str (segment gas pc m) := by
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+1+3*(encoded str).length := ⟨gas-7, by omega⟩
  obtain ⟨t, keep, run⟩ := msg.segment m (j+1)
  exact ⟨j, t, by omega, run.trans (by rw [back]), Scratch.frame keep, (keep.reg _ (by decide)).trans pos, ok⟩

theorem hex (pos : m.get .X4 = .ofNat 64 (address stop xs)) (budget : reserve + 7 ≤ gas) :
    Written m xs stop reserve "&H" (segment gas pc%L.listBody_52 m) :=
  baseText hexMsg rfl (by unfold Printable; decide) (fun _ s => internal (step%L.listBody_68 s)) pos budget

theorem octal (pos : m.get .X4 = .ofNat 64 (address stop xs)) (budget : reserve + 7 ≤ gas) :
    Written m xs stop reserve "&O" (segment gas pc%L.tryOctal_8 m) :=
  baseText octalMsg rfl (by unfold Printable; decide) (fun _ s => internal (step%L.tryOctal_24 s)) pos budget

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
