import GWBasic.Proofs.Text.Expression.Radix.Span

namespace GWBasic.Proofs.Text.Expression.Radix

open Interactive
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry.Flow (head)
open Interactive.Entry.Flow.Expression.Radix (Base small)
open Spec (Code Token)
open Record (unpack)
open Screen (Aligned)
open Spec.Tokenizer
open Interactive.Entry.Flow.Lexical (taken drop_taken)

variable {xs ys : Code} {cs : List Char} {c : Char} {base : Base}

/-! A hexadecimal or octal tag at a scanner boundary must have come
from an ampersand. Its payload is one contiguous run of digits. -/

section
def prefixed (base : Base) (t : Token) :=
  (base = .hex ∧ t = .hex) ∨ (base = .octal ∧ t = .octal)

variable {t : Token}

private def Other (code : Code) := ∀ rest, code ≠ t :: rest

private theorem characters (tag : prefixed base t) (cs : List Char) (f : Char → Char := id) :
    Other (t := t) (cs.map fun c => Token.char (f c)) := by
  rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> cases cs <;> exact fun _ => nofun

private theorem number (tag : prefixed base t) (target : Bool) (cs : List Char) :
    Other (t := t) (decimal target cs).1 := by
  dsimp only [decimal,Id.run,pure,Pure.pure]
  generalize digits cs = z
  obtain ⟨ds,ys⟩ := z
  dsimp only
  split
  · exact characters tag _
  rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> split <;> exact fun _ => nofun

private theorem name (tag : prefixed base t) (c : Char) (cs : List Char) :
    Other (t := t) (word c cs).1 := by
  dsimp only [word]
  generalize Spec.Keyword.read _ = kw
  cases kw with
  | some k =>
    rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> cases k <;> exact fun _ => nofun
  | none =>
    dsimp only
    split
    · rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact fun _ => nofun
    · exact characters tag _

private theorem beginPrefix (tag : prefixed base t) (target : Bool) (c : Char) (cs : List Char)
    (other : c ≠ '&') : Other (t := t) (Record.unit c (chunk target c cs).1) := by
  unfold Record.unit
  split
  · dsimp only [chunk]
    split
    · exact number tag _ _
    dsimp only
    unfold Spec.Tokenizer.read
    split
    · exact characters tag _
    · exact characters tag _
    · rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact fun _ => nofun
    · contradiction
    · split
      · exact name tag _ _
      · rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact fun _ => nofun
  · rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact fun _ => nofun

theorem ampersand (tag : prefixed base t) (h : Aligned (t::xs)) :
    ∃ k target cs, Text ('&' :: cs) ∧ t::xs = Record.pack (k+1) target ('&' :: cs) := by
  obtain ⟨k,target,cs,ok,start⟩ := h
  induction k generalizing target cs with
  | zero => contradiction
  | succ k ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      by_cases amp : c = '&'
      · subst c;exact ⟨k,target,cs,ok,start⟩
      have valid := (Interactive.Entry.Store.chunk_ok ok target).2
      have other := beginPrefix tag target c cs amp
      rw [Record.pack] at start
      dsimp only at start
      cases eq : Record.unit c (chunk target c cs).1 with
      | nil =>
        rw [eq,List.nil_append] at start
        exact ih _ _ valid start
      | cons x ts =>
        rw [eq,List.cons_append] at start
        obtain rfl := (List.cons.inj start).1
        exact False.elim (other ts eq)

end

/-! The character after the digit run also terminates the expanded
spelling. In particular a space before AND stops the hexadecimal run. -/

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
