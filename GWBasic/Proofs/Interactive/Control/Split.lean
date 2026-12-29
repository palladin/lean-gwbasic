import GWBasic.Proofs.Interactive.Control.Dispatch

/-! The source parser slices off one statement before it parses any
arguments. The machine leaves the delimiter in memory. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token Keyword spaces)
open Spec.Parser (skipSeparators splitStatement command)
open Store (CodeOK)

def splitArgs (xs : Code) := splitStatement.split false false xs

def parsed (rest : Code) (cmd : Except Spec.Diagnostic Spec.Statement) :
    Except Spec.Diagnostic (Spec.Statement × Code) :=
  match cmd with
  | .error d => .error d
  | .ok st => .ok (st, rest)

theorem split_cons {x : Token} (xs : Code)
    (colon : x ≠ .char ':') (comment : x ≠ .char '\'') (quote : x ≠ .char '"') :
    splitArgs (x :: xs) = (x :: (splitArgs xs).1, (splitArgs xs).2) := by
  simp [splitArgs, splitStatement.split, colon, comment, quote]

theorem split_spaces (xs : Code) : splitArgs (spaces xs) =
    (spaces (splitArgs xs).1, (splitArgs xs).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = .char ' '
    · subst x
      rw [split_cons _ (by decide) (by decide) (by decide)]
      simpa [spaces] using ih
    rw [spaces, List.dropWhile_cons, ite_eq_right (by simpa using h)]
    unfold splitArgs
    rw [splitStatement.split]
    split <;> try rfl
    split <;> try rfl
    simp [spaces, h]

variable {code xs : Code} {k : Keyword}

theorem parse_command (start : skipSeparators code = .keyword k :: xs)
    (plain : k ≠ .rem ∧ k ≠ .data ∧ k ≠ .branch ∧ k ≠ .nextLoop ∧ k ≠ .goSub) :
    Spec.parseStatement code = parsed (splitArgs (spaces xs)).2
      (command k (splitArgs (spaces xs)).1) := by
  have split : splitStatement (.keyword k :: xs) =
      (.keyword k :: (splitArgs xs).1, (splitArgs xs).2) := by
    have eq := split_cons (x := .keyword k) xs (by simp) (by simp) (by simp)
    rw [splitStatement]
    · simpa [splitArgs, beq_eq_false_iff_ne.mpr (show Token.keyword k ≠ .keyword .data by simp [plain.2.1])] using eq
    all_goals simp [plain.1, plain.2.2.1, plain.2.2.2.1, plain.2.2.2.2]
  rw [Spec.parseStatement, start, split, split_spaces]
  dsimp only
  cases command k (spaces (splitArgs xs).1) <;> rfl

theorem split_empty (ok : CodeOK xs) :
    (splitArgs xs).1 = [] ↔ head xs = 0 ∨ head xs = 39 ∨ head xs = 58 := by
  rw [head_zero ok, head_quote ok, head_colon ok]
  cases xs with
  | nil => simp [splitArgs, splitStatement.split]
  | cons x xs =>
    rw [splitArgs, splitStatement.split]
    by_cases colon : x = .char ':'
    · subst x; simp
    by_cases comment : x = .char '\''
    · subst x; simp
    simp [colon, comment]

theorem split_boundary {tail : Code} (eq : splitArgs xs = ([], tail)) :
    Boundary xs tail := by
  cases xs with
  | nil => cases eq; exact .eol
  | cons x xs =>
    rw [splitArgs, splitStatement.split] at eq
    split at eq
    · rename_i h
      simp only [Bool.not_false, Bool.true_and, beq_iff_eq] at h
      subst x; cases eq; exact .colon
    split at eq
    · rename_i h
      simp only [Bool.not_false, Bool.true_and, beq_iff_eq] at h
      subst x; cases eq; exact .comment
    · split at eq <;> cases eq

theorem split_boundary_part (h : (splitArgs xs).1 = []) :
    Boundary xs (splitArgs xs).2 :=
  split_boundary (by rw [← h])

/-- Syntax errors in stored statements re-enter EDIT. Direct syntax
errors are already covered by report. -/
def Correction : Prop := ∀ {s p stop gas m}, Status s p stop m → 1160000 ≤ gas →
  Sim (Spec.report .terminal s p.line .syntaxError) (exec gas pc%L.syntax m)

end GWBasic.Proofs.Interactive.Entry.Flow
