import GWBasic.Proofs.Text.Measure
import GWBasic.Proofs.Interactive.Lexical.Weight

/-! A tokenized suffix cannot extend the preceding identifier or radix
literal. A leading zero in a line number is the only digit which can
disappear during normalization. -/

namespace GWBasic.Proofs.Text.Measure

open Spec (Code Token Keyword wordChar)
open Spec.Tokenizer
open Interactive.Entry (Reader.chars)
open Interactive.Entry.Flow.Lexical (digits_spec reprint_digits drop_taken)

variable {c y : Char} {cs : List Char} {xs : Code}

theorem upper (c : Char) :
    c.toUpper.isAlpha = c.isAlpha ∧ wordChar c.toUpper = wordChar c ∧
    radixDigit .hex c.toUpper = radixDigit .hex c ∧
    radixDigit .octal c.toUpper = radixDigit .octal c := by
  by_cases small : c.toNat < 256
  · have all : ∀ b : UInt8, let d := Char.ofNat b.toNat
        d.toUpper.isAlpha = d.isAlpha ∧ wordChar d.toUpper = wordChar d ∧
        radixDigit .hex d.toUpper = radixDigit .hex d ∧
        radixDigit .octal d.toUpper = radixDigit .octal d := by decide +kernel
    have h := all c.toNat.toUInt8
    rwa [show c.toNat.toUInt8.toNat = c.toNat % 256 by rfl, Nat.mod_eq_of_lt small, Char.ofNat_toNat] at h
  · have un : c.toUpper = c := by
      unfold Char.toUpper
      split
      · rename_i h
        have le : c.toNat ≤ 122 := UInt32.le_iff_toNat_le.mp h.2
        omega
      · rfl
    simp [un]

def Head (c : Char) (ts : Code) :=
  ∀ y ys, ts = .char y :: ys → c = '0' ∨ y = ':' ∨ y = c ∨ y = c.toUpper

private theorem from_word (c : Char) (cs : List Char) (xs : Code) :
    Head c ((word c cs).1 ++ xs) := by
  intro y ys eq
  dsimp only [word] at eq
  split at eq <;> try (have bad := (List.cons.inj eq).1; contradiction)
  · exact .inr (.inl (Token.char.inj (List.cons.inj eq).1).symm)
  · split at eq
    · exact nomatch (List.cons.inj eq).1
    simp only [String.toList_ofList, List.map_cons, List.cons_append] at eq
    exact .inr (.inr (.inr (Token.char.inj (List.cons.inj eq).1).symm))

private theorem from_read (c : Char) (cs : List Char) (xs : Code) :
    Head c ((Spec.Tokenizer.read c cs).1 ++ xs) := by
  by_cases ap : c = '\''
  · subst c; exact fun _ _ h => .inr (.inr (.inl (Token.char.inj (List.cons.inj h).1).symm))
  by_cases qt : c = '"'
  · subst c; exact fun _ _ h => .inr (.inr (.inl (Token.char.inj (List.cons.inj h).1).symm))
  by_cases short : c = '?'
  · subst c; exact fun _ _ h => nomatch h
  by_cases amp : c = '&'
  · subst c
    intro y ys eq
    have base : (radix cs).1 = .hex ∨ (radix cs).1 = .octal := by
      dsimp only [radix]
      split <;> repeat' first | exact .inl rfl | exact .inr rfl | split
    dsimp only [Spec.Tokenizer.read, List.cons_append] at eq
    rcases base with h | h <;> rw [h] at eq <;> cases eq
  simp only [Spec.Tokenizer.read]
  split
  · exact from_word c cs xs
  · exact fun _ _ h => .inr (.inr (.inl (Token.char.inj (List.cons.inj h).1).symm))

private theorem from_number (c : Char) (cs : List Char) (xs : Code) (target : Bool) (point : c ≠ ' ') :
    Head c ((decimal target (c :: cs)).1 ++ xs) := by
  intro y ys eq
  simp only [decimal, Id.run, pure, Pure.pure] at eq
  split at eq
  · rename_i test
    by_cases zero : c = '0'
    · exact .inl zero
    have dig : c.isDigit := by
      apply Decidable.byContradiction
      intro no
      simp [digits, no, point] at test
    have small : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := Char.isDigit_iff_toNat.mp dig
    have ne : c.toNat.toUInt8 ≠ 48 := by
      intro h
      have hh : c.toNat % 256 = 48 := congrArg UInt8.toNat h
      exact zero (Char.toNat_inj.mp (show c.toNat = 48 by omega))
    rw [reprint_digits (digits_spec _).2] at eq
    simp only [digits, dig, ite_true, List.map_cons, Interactive.Entry.Scan.Decimal.reference,
      Interactive.Entry.Scan.Decimal.strip, List.dropWhile_cons, beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true,
      List.length_cons, Nat.succ_ne_zero, ite_false, Interactive.Entry.Reader.chars, List.cons_append] at eq
    have same := (Token.char.inj (List.cons.inj eq).1).symm
    change y = Char.ofNat (c.toNat % 256) at same
    rw [Nat.mod_eq_of_lt (by omega), Char.ofNat_toNat] at same
    exact .inr (.inr (.inl same))
  repeat' first | (have bad := (List.cons.inj eq).1; contradiction) | split at eq

structure Boundary (cs : List Char) (ts : Code) : Prop where
  empty : cs = [] → ts = []
  colon : ∀ rest, cs = ':' :: rest → ts = [] ∨ ∃ ys, ts = .char ':' :: ys
  head : ∀ c more, cs = c :: more → Head c ts

theorem boundary (fuel : Nat) (target : Bool) (cs : List Char) :
    Boundary cs (scanLine.loop Spec.textKeywords fuel target cs).1 := by
  constructor
  · rintro rfl; cases fuel <;> rfl
  · rintro rest rfl; cases fuel with
    | zero => exact .inl rfl
    | succ k =>
      rw [scanLine.loop]
      simp only [chunk, show ':'.isDigit = false by rfl, show (':' == '.') = false by rfl,
        Bool.and_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact .inr ⟨_,rfl⟩
  · rintro c more rfl
    cases fuel with
    | zero => exact fun _ _ eq => nomatch eq
    | succ k =>
      rw [scanLine.loop]
      dsimp only
      generalize (scanLine.loop _ k _ _).1 = xs
      unfold chunk
      split
      · rename_i test
        apply from_number
        intro space
        subst c
        change (false || (!target && false && _)) = true at test
        simp at test
      · exact from_read _ _ _

end GWBasic.Proofs.Text.Measure
