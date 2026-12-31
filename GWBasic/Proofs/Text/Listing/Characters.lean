import GWBasic.Proofs.Text.Listing.Words
import GWBasic.Proofs.Text.Listing.Load
import GWBasic.Proofs.Text.Listing.Piece
import GWBasic.Proofs.Interactive.Format.Put

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

open Core AArch64
open Spec (Code Token Keyword)
open Flow (head address head_cons)
open Text.Control (Tokens)
open Text.Record (unpack)
open Store.Extended (tag printable_byte)
open Display (Printable)

variable {m t : CPU.State} {stop gas reserve : Nat} {xs ys : Code} {x : Token}

/-! The two kinds of keyword share the same assembly table. The
printer falls through the entire table for ordinary characters. -/

theorem append_output (xs ys : List UInt8) (rest : Outcome) :
    output (xs ++ ys) rest = output xs (output ys rest) := List.foldr_append

theorem word {b : UInt8} {name : String} (buf : Buffer stop xs m)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen b)
    (matched : (lookup b dictionary).map (·.word) = some name)
    (budget : reserve + 164 ≤ gas) :
    Written m xs stop reserve (name ++ suffix name (head xs)) (segment gas textpc%L.listToken m) := by
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+19+2*dictionary.length :=
    ⟨gas-129,by rw [show dictionary.length = 55 by decide]; omega⟩
  have count : dictionary.length = 55 := by decide
  obtain ⟨g,a,left,fr,run⟩ := table.run short val j
  cases eq : lookup b dictionary with
  | none => rw [eq] at matched; contradiction
  | some k =>
    rw [eq] at run matched
    obtain rfl := Option.some.inj matched
    obtain ⟨v,rfl⟩ := splitGas g 35
    obtain ⟨u,t,lo,spacing,keep⟩ :=
      following (buf.keep fr.mem) ((fr.reg _ (by decide)).trans pos) k.word v
    have whole := (fr.weaken (by decide)).trans keep
    have good : ∀ q ∈ dictionary, Printable (encoded q.word) := by unfold Printable; decide +kernel
    have lettersOk := good k (List.mem_of_find?_eq_some eq)
    have suffixOk : Printable (encoded (suffix k.word (head xs))) := by
      unfold suffix extra
      split
      · unfold Printable;decide
      · split <;> unfold Printable <;> decide
    refine ⟨u,t,by omega,?_,Scratch.frame whole,(whole.reg _ (by decide)).trans pos,?_⟩
    · change segment _ _ _ = output (encoded k.word) (segment _ (finish k.word) _) at run
      rw [run,spacing,encoded_append,append_output]
    · rw [encoded_append];exact lettersOk.append suffixOk

theorem keyword {k : Keyword} (buf : Buffer stop xs m)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen (tag (.keyword k)))
    (budget : reserve + 164 ≤ gas) :
    Written m xs stop reserve (piece (.keyword k) xs) (segment gas textpc%L.listToken m) := by
  have spell : (lookup (tag (.keyword k)) dictionary).map (·.word) = some k.spelling ∧
      bare k.spelling = false := by cases k <;> decide +kernel
  have result := word buf pos val spell.1 budget
  simpa only [piece,suffix,spell.2,Bool.false_and,Bool.false_eq_true,↓reduceIte] using result

theorem reserved {c : Char} (buf : Buffer stop xs m)
    (valid : Tokens (.char c :: xs)) (high : ¬ c.toNat ≤ 126)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen c.toNat.toUInt8)
    (budget : reserve + 164 ≤ gas) :
    Written m xs stop reserve (piece (.char c) xs) (segment gas textpc%L.listToken m) := by
  have table : ∀ b : UInt8, Text.Statement.marker b →
      (lookup b dictionary).map (·.word) =
        some (Spec.expand (Text.Record.expandByte (Char.ofNat b.toNat))) := by decide +kernel
  have found := table c.toNat.toUInt8 ((valid.known c (by simp)).resolve_left high)
  rw [Text.Statement.char_code valid.ok] at found
  rw [piece,ite_eq_right high]
  exact word buf pos val found budget

/-! Literal characters, the hidden ':' of ELSE and the radix prefixes. -/

verify_text L.listBody_52 .. L.listBody_68
verify_text L.tryOctal_8 .. L.tryOctal_24
verify_text L.listChar .. L.listChar_8

private theorem elseTag (ok : Tokens xs) :
    (CPU.widen (head xs) == 161) = ((unpack xs).head? == some (.keyword .otherwise)) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [head_cons]
    cases x with
    | numeric v => cases v <;> rfl
    | keyword k => cases k <;> rfl
    | char c =>
      have test : ∀ b : UInt8, (b.toNat ≤ 126 ∨ Text.Statement.marker b) →
          (CPU.widen b == 161) =
            ((Text.Record.expandByte (Char.ofNat b.toNat)).head? == some (.keyword .otherwise)) :=
        by decide +kernel
      specialize test c.toNat.toUInt8
      rw [Text.Statement.char_code ok.ok, printable_byte (ok.ok c (by simp))] at test
      specialize test (ok.known c (by simp))
      obtain ⟨a,as,eq,_⟩ := Text.Statement.expanded_head ok.ok
      change Text.Record.expandByte c = a :: as at eq
      change (CPU.widen c.toNat.toUInt8 == 161) =
        ((Text.Record.expandByte c ++ unpack xs).head? == _)
      rw [test,eq];rfl
    | _ => rfl

private theorem putChar {c : Char} (char : Store.Printable c)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen c.toNat.toUInt8)
    (budget : reserve + 4 ≤ gas) :
    Written m xs stop reserve (String.singleton c) (segment gas textpc%L.listChar m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 4
  let t := (m.put .X0 (m.get .X1)).put .X30 textpc%L.listChar_8
  have keep : Frame m t [.X0, .X30] := (Frame.refl.put (by decide)).put (by decide)
  have link : CPU.returnPC t .X30 = textpc%L.listChar_8 := by
    unfold CPU.returnPC t; rw [get_put, ite_eq_left rfl]; rfl
  have out : CPU.byte (t.get .X0) = c.toNat.toUInt8 := by
    simp [t, get_put, val, CPU.byte, CPU.widen]
  refine ⟨k, t, by omega, ?_, Scratch.frame keep, (keep.reg _ (by decide)).trans pos, ?_⟩
  · rw [internal (textstep%L.listChar _), internal (textstep%L.listChar_4 _), Display.singleton char.2]
    change segment (k+2) textpc%L.device_put t = _
    rw [segment_put, link, out, internal (textstep%L.listChar_8 _)]; rfl
  · rw [Display.singleton char.2]
    simp [Printable, Store.printable_byte char]; exact char

theorem character {c : Char} (buf : Buffer stop xs m) (char : Store.Printable c)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (val : m.get .X1 = CPU.widen c.toNat.toUInt8)
    (budget : reserve + 139 ≤ gas) :
    Written m xs stop reserve (literal c xs) (segment gas textpc%L.listToken m) := by
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+19+2*dictionary.length :=
    ⟨gas-129,by rw [show dictionary.length = 55 by decide]; omega⟩
  have count : dictionary.length = 55 := by decide
  obtain ⟨g,a,left,fr,test⟩ := table.run short val j
  have miss : ∀ b : UInt8, b.toNat ≤ 126 → (lookup b dictionary).isSome = false := by decide +kernel
  have charPC : lookup c.toNat.toUInt8 dictionary = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (miss _ (by rw [Store.printable_byte char]; exact char.2)))
  rw [charPC] at test
  obtain ⟨k, rfl⟩ := splitGas g 2
  have code : segment (j+19+2*dictionary.length) textpc%L.listToken m = segment (k+2) textpc%L.list_after_OR a := test
  rw [code, internal (textstep%L.list_after_OR _), internal (textstep%L.list_after_OR_4 _), literal]
  let b := compared a .X1 58
  have plain {t : CPU.State} {u} (kept : Frame m t [.X0, .X27, .X30]) (le : reserve + 4 ≤ u) :
      Written m xs stop reserve (String.singleton c) (segment u textpc%L.listChar t) := by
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
    have kept : Frame m t [.X0, .X27, .X30] :=
      ((((fr.weaken (by decide)).cmp).put (by decide)).put (by decide)).cmp
    have eq : t.equal = ((unpack xs).head? == some (.keyword .otherwise)) := by
      have ptr : p = .ofNat 64 (address stop xs) := by
        unfold p b
        rw [get_compared, fr.reg _ (by decide), pos, small_mask buf.fits]
      have read : b.read p = head xs := by rw [ptr]; exact (buf.keep fr.mem).read
      simp only [t, compared_eq, get_put, ite_true, read, elseTag buf.tokens]
    rw [internal (textstep%L.list_after_OR_8 _), internal (textstep%L.list_after_OR_12 _),
      get_put, ite_eq_left rfl, read_put, internal (textstep%L.list_after_OR_16 _),
      internal (textstep%L.list_after_OR_20 _)]
    change Written _ _ _ _ (if true && _ then _ else _)
      (segment u (if t.equal then textpc%L.listBody else textpc%L.listChar) t)
    rw [eq, Bool.true_and]
    split
    · exact ⟨u, t, by omega, rfl, Scratch.frame kept, (kept.reg _ (by decide)).trans pos, by unfold Printable; decide⟩
    · exact plain kept (by omega)
  · have ne : (!b.equal) = true := by simp [← Bool.not_eq_true, colon, isColon]
    rw [ite_eq_left ne, beq_eq_false_iff_ne.mpr isColon, Bool.false_and, ite_eq_right (by decide)]
    exact plain ((fr.weaken (by decide)).cmp) (by omega)

private theorem hexMsg : Message textpc%L.listBody_52 textpc%L.listBody_68 [38, 72] :=
  .byte textstep%L.listBody_52 textstep%L.listBody_56 (by decide +kernel) (by decide +kernel)
    (.byte textstep%L.listBody_60 textstep%L.listBody_64 (by decide +kernel) (by decide +kernel) (.done _))
private theorem octalMsg : Message textpc%L.tryOctal_8 textpc%L.tryOctal_24 [38, 79] :=
  .byte textstep%L.tryOctal_8 textstep%L.tryOctal_12 (by decide +kernel) (by decide +kernel)
    (.byte textstep%L.tryOctal_16 textstep%L.tryOctal_20 (by decide +kernel) (by decide +kernel) (.done _))

private theorem baseText {pc dst : Int64} {str : String} (msg : Message pc dst (encoded str))
    (len : (encoded str).length = 2) (ok : Printable (encoded str))
    (back : ∀ gas s, segment (gas+1) dst s = segment gas textpc%L.listBody s)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (budget : reserve + 7 ≤ gas) :
    Written m xs stop reserve str (segment gas pc m) := by
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+1+3*(encoded str).length := ⟨gas-7, by omega⟩
  obtain ⟨t, keep, run⟩ := msg m (j+1)
  exact ⟨j, t, by omega, run.trans (congrArg (output (encoded str)) (back j t)), Scratch.frame keep, (keep.reg _ (by decide)).trans pos, ok⟩

theorem hex (pos : m.get .X4 = .ofNat 64 (address stop xs)) (budget : reserve + 7 ≤ gas) :
    Written m xs stop reserve "&H" (segment gas textpc%L.listBody_52 m) :=
  baseText hexMsg rfl (by unfold Printable; decide) (fun _ s => internal (textstep%L.listBody_68 s)) pos budget

theorem octal (pos : m.get .X4 = .ofNat 64 (address stop xs)) (budget : reserve + 7 ≤ gas) :
    Written m xs stop reserve "&O" (segment gas textpc%L.tryOctal_8 m) :=
  baseText octalMsg rfl (by unfold Printable; decide) (fun _ s => internal (textstep%L.tryOctal_24 s)) pos budget

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
