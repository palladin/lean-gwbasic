import GWBasic.Proofs.Text.Expression.Consume
import GWBasic.Proofs.Text.Expression.Priority

namespace GWBasic.Proofs.Text.Expression.Incoming

open Control (Tokens)
open Interactive.Entry.Flow (splitArgs head)
open Statement (spelling)
open Record (unpack)
open Spec (Code Token identifier)
open Spec.Expression (infix? Infix)
open Spec.Parser (operator?)
open Screen (Aligned)

variable {xs ys : Code} {t : Token}

/-! Unroll the five numeric operator levels once, keeping the
source evaluator independent of the order of the machine's tests. -/

def bits (xs : Code) : Option (Nat × Infix × Code) :=
  match identifier xs with
  | ("AND", tail) => some (2, .andBits, tail)
  | ("OR", tail) => some (1, .orBits, tail)
  | _ => none

def arithmetic (xs : Code) : Option (Nat × Infix × Code) :=
  match operator? 1 xs with
  | some (op,ts) => some (7,.arithmetic op,ts)
  | none => match operator? 2 xs with
    | some (op,ts) => some (6,.arithmetic op,ts)
    | none => match operator? 3 xs with
      | some (op,ts) => some (5,.arithmetic op,ts)
      | none => match operator? 4 xs with
        | some (op,ts) => some (4,.arithmetic op,ts)
        | none => match operator? 5 xs with
          | some (op,ts) => some (3,.arithmetic op,ts)
          | none => bits xs

theorem unroll (xs : Code) (no : ∀ tail, xs ≠ .char '^' :: tail) :
    infix? xs = arithmetic xs := by
  rw [infix?]
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have eq : List.range' [1:6].start [1:6].size [1:6].step = [1,2,3,4,5] := rfl
    rw [eq]
    unfold arithmetic
    simp only [List.forIn_cons,List.forIn_nil,Id.run]
    cases operator? 1 xs with
    | some p => cases p; rfl
    | none =>
    cases operator? 2 xs with
    | some p => cases p; rfl
    | none =>
    cases operator? 3 xs with
    | some p => cases p; rfl
    | none =>
    cases operator? 4 xs with
    | some p => cases p; rfl
    | none =>
    cases operator? 5 xs with
    | some p => cases p; rfl
    | none =>
      change (match identifier xs with
        | ("AND", tail) => pure (some (2, Infix.andBits, tail))
        | ("OR", tail) => pure (some (1, Infix.orBits, tail))
        | _ => pure none : Id (Option (Nat × Infix × Code))) = bits xs
      unfold bits
      split <;> rfl
  · exact no

/-! No incoming operator. A spelling such as AND in the specification
is an operator only if it occupies a complete word. -/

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
