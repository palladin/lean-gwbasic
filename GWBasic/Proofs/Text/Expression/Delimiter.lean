import GWBasic.Proofs.Text.Expression.Operators
import GWBasic.Proofs.Text.Expression.Priority

/-! No incoming operator. A spelling such as AND in the specification
is an operator only if it occupies a complete word. -/

namespace GWBasic.Proofs.Text.Expression.Incoming

open Control (Tokens)
open Interactive.Entry.Flow (splitArgs split_cons head head_cons)
open Statement (spelling marker nameOf)
open Record (unpack)
open Spec (Code Token Op spaces identifier)
open Spec.Expression (infix? Infix)
open Spec.Parser (operator?)
open Screen (named Aligned)

variable {xs ys : Code} {t : Token} {c : Char} {n : Nat}

open Interactive.Entry.Flow (begins)

theorem inactive (plus : ¬begins (.char '+') xs) (minus : ¬begins (.char '-') xs)
    (mul : ¬begins (.char '*') xs) (div : ¬begins (.char '/') xs)
    (quot : ¬begins (.char '\\') xs) (mod : ¬begins (.keyword .modulo) xs)
    (pow : ¬begins (.char '^') xs) (lt : ¬begins (.char '<') xs)
    (eq : ¬begins (.char '=') xs) (gt : ¬begins (.char '>') xs)
    (a : (identifier xs).1 ≠ "AND") (o : (identifier xs).1 ≠ "OR") :
    infix? xs = none := by
  have absent (i : Nat) : operator? i xs = none := by
    unfold operator?; split
    · exact False.elim (mul ⟨_,rfl⟩)
    · exact False.elim (div ⟨_,rfl⟩)
    · exact False.elim (quot ⟨_,rfl⟩)
    · exact False.elim (mod ⟨_,rfl⟩)
    · exact False.elim (plus ⟨_,rfl⟩)
    · exact False.elim (minus ⟨_,rfl⟩)
    · dsimp only
      split <;> first | rfl | exact False.elim (lt ⟨_,rfl⟩)
                       | exact False.elim (eq ⟨_,rfl⟩) | exact False.elim (gt ⟨_,rfl⟩)
    · rfl
  rw [unroll xs (fun ts e => pow ⟨ts,e⟩),arithmetic,absent,absent,absent,absent,absent]
  change bits xs = none
  unfold bits
  split
  · rename_i t e;exact False.elim (a (by rw [e]))
  · rename_i t e;exact False.elim (o (by rw [e]))
  · rfl


private theorem modulo (a : Tokens xs) (found : begins (.keyword .modulo) (args xs)) :
    head xs = 243 := by
  apply (a.symbol 243).mp
  obtain ⟨ys,eq⟩ := found
  unfold args at eq
  generalize unpack xs = us at eq ⊢
  cases us with
  | nil => contradiction
  | cons y ys =>
    rw [splitArgs,Spec.Parser.splitStatement.split] at eq
    split at eq
    · contradiction
    split at eq
    · contradiction
    dsimp only at eq
    rw [(List.cons.inj eq).1];rfl

theorem noneOfPriority (valid : Tokens xs) (align : Aligned xs) (no : priority (head xs) = 39) :
    infix? (args xs) = none := by
  apply inactive
  · intro yes
    have eq : head xs = 43 := (valid.begins 43).mpr yes
    rw [eq] at no;contradiction
  · intro yes
    have eq : head xs = 45 := (valid.begins 45).mpr yes
    rw [eq] at no;contradiction
  · intro yes
    have eq : head xs = 42 := (valid.begins 42).mpr yes
    rw [eq] at no;contradiction
  · intro yes
    have eq : head xs = 47 := (valid.begins 47).mpr yes
    rw [eq] at no;contradiction
  · intro yes
    have eq : head xs = 92 := (valid.begins 92).mpr yes
    rw [eq] at no;contradiction
  · intro yes
    have eq : head xs = 243 := modulo valid yes
    rw [eq] at no;contradiction
  · intro yes
    have eq : head xs = 94 := (valid.begins 94).mpr yes
    rw [eq] at no;contradiction
  · intro yes
    have eq : head xs = 60 := (valid.begins 60).mpr yes
    rw [eq] at no;contradiction
  · intro yes
    have eq : head xs = 61 := (valid.begins 61).mpr yes
    rw [eq] at no;contradiction
  · intro yes
    have eq : head xs = 62 := (valid.begins 62).mpr yes
    rw [eq] at no;contradiction
  · intro yes
    have eq : head xs = 238 := by
      obtain ⟨ys,rfl⟩ := Screen.compressed (b := 238) (name := "AND") align
        (by decide) (by decide) yes
      rfl
    rw [eq] at no;contradiction
  · intro yes
    have eq : head xs = 239 := by
      obtain ⟨ys,rfl⟩ := Screen.compressed (b := 239) (name := "OR") align
        (by decide) (by decide) yes
      rfl
    rw [eq] at no;contradiction

end GWBasic.Proofs.Text.Expression.Incoming
