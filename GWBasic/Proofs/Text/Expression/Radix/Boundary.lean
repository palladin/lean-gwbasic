import GWBasic.Proofs.Text.Expression.Radix.Span
import GWBasic.Proofs.Text.Listing.Read

/-! Character, byte and source consumption agree even when a statement
delimiter follows the literal. -/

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

open Interactive.Entry.Flow (Shape space_free)
open Spec.Parser (digit)

theorem Span.noDigit (s : Span base cs xs) {t : Token} (eq : args (final base xs) = t::ys) :
    digit base.radix t = none := by
  cases t with
  | char d =>
    unfold args splitArgs at eq
    cases start : unpack (final base xs) with
    | nil => rw [start] at eq;contradiction
    | cons a ts =>
      rw [start,Spec.Parser.splitStatement.split] at eq
      split at eq; · contradiction
      split at eq; · contradiction
      simp only [List.cons.injEq] at eq
      obtain rfl := eq.1
      exact s.last d ts start
  | _ => rfl

theorem Span.stop (s : Span base cs xs) (ok : Tokens xs) :
    decode base (head (final base xs)) = none := by
  have valid : Tokens (final base xs) := by unfold final;split;exact ok.rest;exact ok
  cases eq : decode base (head (final base xs)) with
  | none => rfl
  | some d =>
    have bounds := range eq
    let a := Char.ofNat (head (final base xs)).toNat
    obtain ⟨ys,e⟩ := Control.Path.symbol valid (b := head (final base xs)) rfl (by omega) (by omega)
    have small : a.toNat ≤ 126 := by unfold a;rw [Interactive.Entry.Reader.char_code];omega
    have same : unpack (final base xs) = .char a :: unpack ys := by
      change final base xs = .char a :: ys at e
      rw [e]
      simp [unpack,Record.unpackToken,Record.expandByte,small]
    cases eq.symm.trans (s.last a _ same)

theorem Span.tokens (_s : Span base cs xs) (valid : Tokens (seq cs xs)) : Tokens xs := by
  unfold seq at valid
  exact valid.sub (List.subset_append_right _ _)

theorem Span.source (s : Span base cs xs) (valid : Tail r (seq cs xs)) : Tail r xs := by
  induction cs with
  | nil => exact valid
  | cons c cs ih =>
    have shape := valid.shape
    rw [s.seq_eq] at shape
    have tail := shape.step
    simp [Interactive.Entry.Flow.Lexical.stepMode,s.properties.2.2.2.1,s.properties.2.2.2.2] at tail
    exact ih s.tail (valid.drop tail)

theorem Span.input (s : Span base cs xs) (valid : Tail r (seq cs xs)) : Input r (spaces xs) :=
  ⟨(s.source valid).spaced,s.aligned.spaces,space_free _⟩

theorem Span.sizes (s : Span base cs xs) :
    (args (seq cs xs)).length = cs.length + (args xs).length ∧
    size (seq cs xs) = cs.length + size xs ∧ rest (seq cs xs) = rest xs := by
  induction cs with
  | nil => exact ⟨by simp [seq],by simp [seq],rfl⟩
  | cons c cs ih =>
    obtain ⟨a,b,k⟩ := ih s.tail
    have len : size (seq (c::cs) xs) = size (seq cs xs) + 1 := rfl
    rw [s.split.1,len,s.split.2,List.length_cons,List.length_cons]
    exact ⟨by omega,by omega,k⟩

theorem Span.taken (s : Span base cs xs) : Taken (seq cs xs) xs := by
  induction cs with
  | nil => exact .refl
  | cons c cs ih =>
    have step : Taken (seq (c::cs) xs) (seq cs xs) := ⟨[.char c],s.seq_eq,s.split.1⟩
    exact step.trans (ih s.tail)

theorem Span.consumed (s : Span base (c::cs) xs) (valid : Tokens xs) :
    Consumed (seq (c::cs) xs) (spaces xs) := by
  obtain ⟨a,b,k⟩ := s.sizes
  rw [List.length_cons] at a b
  have := valid.length
  have le : (spaces (args xs)).length ≤ (args xs).length := (List.dropWhile_suffix _).length_le
  exact ⟨by rw [trimmed valid];omega,by omega,(sameRest valid).trans k.symm,s.taken.spaced⟩

end GWBasic.Proofs.Text.Expression.Radix
