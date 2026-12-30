import GWBasic.Proofs.Interactive.Expression.Finish
import GWBasic.Proofs.Text.Expression.Point

/-! Digit runs use individual character tokens. The span records the
lexical boundary so an expanded keyword cannot extend the numeral. -/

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

open Spec.Parser (digit)

def seq (cs : List Char) (xs : Code) := cs.map Token.char ++ xs

def value (base : Base) (acc : Nat) : List Char → Nat
  | [] => acc
  | c::cs => value base (acc * base.radix + (digit base.radix (.char c)).getD 0) cs

def final (base : Base) (xs : Code) :=
  if base = .decimal then spaces xs else xs

structure Span (base : Base) (cs : List Char) (xs : Code) : Prop where
  printable : Text cs
  digits : ∀ c ∈ cs, (digit base.radix (.char c)).isSome
  aligned : Aligned xs
  last : ∀ c ys, unpack (final base xs) = .char c :: ys → digit base.radix (.char c) = none

theorem Span.tail (s : Span base (c::cs) xs) : Span base cs xs :=
  ⟨s.printable.tail,fun d m => s.digits d (by simp [m]),s.aligned,s.last⟩

theorem Span.first (s : Span base (c::cs) xs) :
    ∃ d, digit base.radix (.char c) = some d ∧
      decode base (head (seq (c::cs) xs)) = some d ∧ d < base.radix := by
  obtain ⟨d,h⟩ := Option.isSome_iff_exists.mp (s.digits c (by simp))
  have decodeEq : decode base (head (seq (c::cs) xs)) = some d := by
    change digit base.radix (.char (Char.ofNat c.toNat.toUInt8.toNat)) = some d
    rw [Interactive.Entry.Store.printable_byte (s.printable c (by simp)),Char.ofNat_toNat,h]
  exact ⟨d,h,decodeEq,small decodeEq⟩

theorem Span.properties (s : Span base (c::cs) xs) :
    c.toNat ≤ 126 ∧ c ≠ ' ' ∧ c ≠ ':' ∧ c ≠ '\'' ∧ c ≠ '"' := by
  have digit := s.digits c (by simp)
  refine ⟨(s.printable c (by simp)).2,?_,?_,?_,?_⟩
  all_goals intro eq;subst c;cases base <;> contradiction

theorem Span.seq_eq (s : Span base (c::cs) xs) :
    unpack (seq (c::cs) xs) = .char c :: unpack (seq cs xs) := by
  simp [seq,unpack,Record.unpackToken,Record.expandByte,s.properties.1]

theorem Span.split (s : Span base (c::cs) xs) :
    args (seq (c::cs) xs) = .char c :: args (seq cs xs) ∧
    rest (seq (c::cs) xs) = rest (seq cs xs) := by
  obtain ⟨_,_,a,b,d⟩ := s.properties
  rw [args,rest,s.seq_eq,Interactive.Entry.Flow.split_cons _ (by simpa) (by simpa) (by simpa)]
  exact ⟨rfl,rfl⟩

theorem Span.noSpace (s : Span base (c::cs) xs) :
    spaces (seq (c::cs) xs) = seq (c::cs) xs := by
  have ne := s.properties.2.1
  simp [seq,spaces,ne]

theorem Span.bound (s : Span base cs xs) : n ≤ value base n cs := by
  induction cs generalizing n with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [value]
    apply Nat.le_trans _ (ih s.tail)
    cases base <;> simp only [Base.radix] <;> omega

end GWBasic.Proofs.Text.Expression.Radix
