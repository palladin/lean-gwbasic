import GWBasic.Proofs.Text.Expression.Radix.Prefix

/-! The character after the digit run also terminates the expanded
spelling. In particular a space before AND stops the hexadecimal run. -/

namespace GWBasic.Proofs.Text.Expression.Radix

open Interactive
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry.Flow (splitArgs packed head size)
open Interactive.Entry.Flow.Expression.Radix (Base decode range small)
open Statement (Fragment Cursor)
open Spec (Code Token spaces)
open Record (unpack)
open Screen (Aligned)
open Control (Tail Tokens)

variable {r : Fragment} {xs ys : Code} {cs : List Char} {c : Char} {base : Base} {n : Nat}

open Spec.Tokenizer
open Interactive.Entry.Flow.Lexical (taken drop_taken)
open Interactive.Entry.Store (CodeOK printable_byte)

variable {t : Token}

private theorem digitOf (tag : prefixed base t) (ok : Printable c)
    (yes : radixDigit t c) (up : c.toUpper = c) : (Spec.Parser.digit base.radix (.char c)).isSome := by
  have table : ∀ b : UInt8, let x := Char.ofNat b.toNat
      radixDigit t x → x.toUpper = x → (Spec.Parser.digit base.radix (.char x)).isSome := by
    rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  specialize table c.toNat.toUInt8
  rw [printable_byte ok,Char.ofNat_toNat] at table
  exact table yes up

private theorem next (tag : prefixed base t) (ok : Text (cs.dropWhile (radixDigit t)))
    (k : Nat) (target : Bool) (x : Char) (xs : Code)
    (eq : unpack (Record.pack k target (cs.dropWhile (radixDigit t))) = .char x :: xs) :
    Spec.Parser.digit base.radix (.char x) = none := by
  rw [Record.pack_inverse k target ok] at eq
  have h := Measure.boundary k target (cs.dropWhile (radixDigit t))
  cases tail : cs.dropWhile (radixDigit t) with
  | nil => rw [h.empty tail] at eq;contradiction
  | cons a rest =>
    have stop := List.head?_dropWhile_not (radixDigit t) cs
    rw [tail] at stop ok
    change radixDigit t a = false at stop
    have table : ∀ b : UInt8, let y := Char.ofNat b.toNat
        radixDigit t y = false → y ≠ '0' ∧ Spec.Parser.digit base.radix (.char y) = none ∧
          Spec.Parser.digit base.radix (.char y.toUpper) = none := by
      rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
    specialize table a.toNat.toUInt8
    rw [printable_byte (ok a (by simp)),Char.ofNat_toNat] at table
    obtain ⟨nz,plain,upper⟩ := table stop
    rcases h.head _ _ tail _ _ eq with rfl|rfl|rfl|rfl
    · contradiction
    · rcases tag with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
    · exact plain
    · exact upper

private theorem spelling (tag : prefixed base t)
    (valid : CodeOK (t :: ((cs.takeWhile (radixDigit t)).map fun d => .char d.toUpper)))
    (ok : Text (cs.dropWhile (radixDigit t))) (k : Nat) (target : Bool) :
    Span base ((cs.takeWhile (radixDigit t)).map Char.toUpper)
      (Record.pack k target (cs.dropWhile (radixDigit t))) := by
  have text : Text ((cs.takeWhile (radixDigit t)).map Char.toUpper) := by
    intro c member
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp member
    exact valid _ (.tail _ (List.mem_map.mpr ⟨a,m,rfl⟩))
  refine ⟨text,?_,⟨k,target,_,ok,rfl⟩,?_⟩
  · intro c member
    have printable := text c member
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp member
    apply digitOf tag printable
    · have h := taken m
      rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩
      · rwa [(Measure.upper a).2.2.1]
      · rwa [(Measure.upper a).2.2.2]
    · have id : ∀ b : UInt8, (Char.ofNat b.toNat).toUpper.toUpper = (Char.ofNat b.toNat).toUpper :=
        by decide +kernel
      by_cases small : a.toNat < 256
      · specialize id a.toNat.toUInt8
        rwa [show a.toNat.toUInt8.toNat = a.toNat % 256 by rfl,Nat.mod_eq_of_lt small,
          Char.ofNat_toNat] at id
      · have other : a.toUpper = a := by
          unfold Char.toUpper
          split
          · rename_i h
            have le : a.toNat ≤ 122 := UInt32.le_iff_toNat_le.mp h.2
            omega
          · rfl
        rw [other,other]
  · have ne : base ≠ .decimal := by rcases tag with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    rw [final,ite_eq_right ne]
    exact next tag ok k target

theorem based (tag : prefixed base t) (h : Aligned (t::xs)) :
    ∃ cs ys, Span base cs ys ∧ xs = seq cs ys := by
  obtain ⟨k,target,cs,ok,start⟩ := ampersand tag h
  obtain ⟨valid,rest⟩ := Interactive.Entry.Store.chunk_ok ok target
  rw [Record.pack] at start
  have chunkEq : chunk target '&' cs = ((Spec.Tokenizer.read '&' cs).1,(Spec.Tokenizer.read '&' cs).2,false) :=
    by cases target <;>rfl
  rw [chunkEq] at start valid rest
  simp only [Spec.Tokenizer.read,Record.unit,show '&'.isAlpha = false by rfl,Bool.false_eq_true,
    ↓reduceIte,drop_taken,List.cons_append] at start valid rest
  obtain ⟨rfl,eq⟩ := List.cons.inj start
  generalize nextMode _ _ _ _ _ = mode at eq
  refine ⟨_,_,spelling tag valid rest k mode,?_⟩
  simpa only [seq,List.map_map,Function.comp_def] using eq

end GWBasic.Proofs.Text.Expression.Radix
