import GWBasic.Proofs.Text.Expression.Consume

/-! Unroll the five numeric operator levels once, keeping the
source evaluator independent of the order of the machine's tests. -/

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

end GWBasic.Proofs.Text.Expression.Incoming
