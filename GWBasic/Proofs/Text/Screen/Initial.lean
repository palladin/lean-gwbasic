import GWBasic.Proofs.Text.Statement.Chain
import GWBasic.Proofs.Interactive.Control.Split

namespace GWBasic.Proofs.Text.Screen

open Interactive
open Interactive.Entry.Store (Text CodeOK)
open Interactive.Entry.Flow (head)
open Spec (Code Token spaces)
open Spec.Tokenizer
open Statement (Fragment normalized)

/-! A byte above the source alphabet can only be produced by the
word scanner. The following input starts at a whole scanner chunk. -/

section
open Record (pack unit)

variable {xs ys : Code} {cs : List Char} {c : Char} {target : Bool} {k : Nat}

private theorem past {zs : Code} (ok : CodeOK xs) (pre : Code)
    (eq : xs ++ ys = pre ++ Token.char c :: zs) (large : 126 < c.toNat) :
    ∃ ds, ys = ds ++ Token.char c :: zs := by
  induction xs generalizing pre with
  | nil => exact ⟨_,eq⟩
  | cons t xs ih =>
    cases pre with
    | nil =>
      have tag : t = .char c := (List.cons.inj eq).1
      exact False.elim (Nat.not_lt_of_ge (ok c (by simp [tag])).2 large)
    | cons a pre => exact ih ok.tail pre (List.cons.inj eq).2

theorem following (legal : Text cs) (pre : Code)
    (eq : Record.pack k target cs = pre ++ Token.char c :: xs) (large : 126 < c.toNat) :
    Aligned xs := by
  induction k generalizing target cs pre with
  | zero => cases pre <;> contradiction
  | succ k ih =>
    cases cs with
    | nil => cases pre <;> contradiction
    | cons d cs =>
      obtain ⟨ok,tail⟩ := Interactive.Entry.Store.chunk_ok legal target
      rw [Record.pack] at eq
      dsimp only [unit] at eq
      split at eq
      · obtain ⟨ds,h⟩ := past ok pre eq large
        exact ih tail ds h
      · cases pre with
        | nil => exact ⟨_,_,_,tail,(List.cons.inj eq).2.symm⟩
        | cons a pre => exact ih tail pre (List.cons.inj eq).2

theorem afterMarker {r : Fragment} (start : normalized r = .char c :: xs)
    (large : 126 < c.toNat) : Aligned xs := by
  have suf := (show List.IsSuffix (normalized r) r.encoded.body from List.dropWhile_suffix _).trans r.suffix
  rw [start] at suf
  obtain ⟨pre,eq⟩ := suf
  refine following (cs := Interactive.Entry.Reader.chars r.origin.text)
    (k := r.origin.text.length) (target := false) ?_ pre eq.symm large
  intro d hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
  rw [Interactive.Entry.Store.Printable, Interactive.Entry.Reader.char_code]
  exact r.origin.legal.printable b hb

end

/-! Reading a space or a letter from the beginning of a tokenized
chunk. Normalization can discard leading zeroes, but the result of a
line-number conversion still begins with a digit. -/

open Record (unpack)

variable {xs ys : Code} {cs : List Char} {c : Char} {target : Bool} {k : Nat}

private theorem fromZero {d : Char}
    (h : (scanLine.loop Spec.textKeywords (k+1) target ('0'::cs)).1 = .char d :: xs) :
    d.isDigit := by
  rw [scanLine.loop] at h
  dsimp only at h
  generalize (scanLine.loop _ k _ _).1 = ys at h
  simp only [chunk,show '0'.isDigit = true by rfl,Bool.true_or,ite_true,decimal,Id.run,pure,Pure.pure] at h
  split at h
  · obtain ⟨a,bs,eq,digit⟩ := Piece.firstDigit (coefficient (digits ('0'::cs)).1)
    rw [eq] at h
    exact (Token.char.inj (List.cons.inj h).1) ▸ digit
  repeat' first | (have bad := (List.cons.inj h).1; contradiction) | split at h

theorem initial {d : Char} (ok : Text (c::cs))
    (h : unpack (Record.pack (k+1) target (c::cs)) = .char d :: xs)
    (test : d.isDigit = false) (ne : d ≠ ':') : d = c ∨ d = c.toUpper := by
  rw [Record.pack_inverse _ _ ok] at h
  rcases (Measure.boundary (k+1) target (c::cs)).head c cs rfl _ _ h with rfl | colon | eq
  · rw [fromZero h] at test; contradiction
  · contradiction
  · exact eq

theorem Aligned.tailSpace (h : Aligned (.char ' ' :: xs)) : Aligned xs := by
  obtain ⟨k,target,cs,ok,eq⟩ := h
  cases k with
  | zero => contradiction
  | succ k =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      have same : unpack (Record.pack (k+1) target (c::cs)) = .char ' ' :: unpack xs := by rw [←eq];rfl
      have blank : c = ' ' := by
        have first := initial ok same rfl (by decide)
        rcases first with a | b
        · exact a.symm
        · have rev : ∀ b : UInt8, ' ' = (Char.ofNat b.toNat).toUpper → Char.ofNat b.toNat = ' ' := by decide +kernel
          specialize rev c.toNat.toUInt8
          rw [Interactive.Entry.Store.printable_byte (ok c (by simp)),Char.ofNat_toNat] at rev
          exact rev b
      subst c
      rw [Record.pack] at eq
      simp only [chunk,show ' '.isDigit = false by rfl,show (' ' == '.') = false by rfl,
        Bool.and_false,Bool.false_and,Bool.or_self,Bool.false_eq_true,↓reduceIte] at eq
      change .char ' ' :: xs = .char ' ' :: Record.pack k _ cs at eq
      exact ⟨_,_,_,ok.tail,(List.cons.inj eq).2⟩

theorem Aligned.spaces (h : Aligned xs) : Aligned (Spec.spaces xs) := by
  induction xs with
  | nil => exact h
  | cons t xs ih =>
    rw [Spec.spaces,List.dropWhile_cons]
    split
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      exact ih h.tailSpace
    · exact h

end GWBasic.Proofs.Text.Screen
