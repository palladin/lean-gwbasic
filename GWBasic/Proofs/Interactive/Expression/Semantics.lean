import GWBasic.Spec.Parser
import GWBasic.Spec.Print

/-! Composition laws for the expression parser and evaluator. They
allow induction on the input while preserving warnings that happen
before a later parse error. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand factor expression primary rejectAfter trailingError)

abbrev Result := Evaluation (Value × Code)

def read (vars : Values) : Except Diagnostic (Expr × Code) → Result
  | .error d => .error d
  | .ok (e, rest) => (e.eval vars).bind fun v => .ok (v, rest)

def evaluate (vars : Values) (xs : Code) := read vars (factor xs)
def full (vars : Values) (xs : Code) := read vars (expression xs)

def operator : Code → Bool
  | .char op :: _ => op == '/'
  | _ => false

def check (rest : Code) (v : Value) : Result :=
  if operator rest then .error (trailingError rest) else .ok (v, rest)

def close (kind : Option NumericType) : Value × Code → Result
  | (v, .char ')' :: rest) =>
    match kind with
    | none => check (spaces rest) v
    | some k => (v.coerceTo k).bind (check (spaces rest))
  | _ => .error .syntaxError

theorem bind_assoc (r : Evaluation α) (f : α → Evaluation β) (g : β → Evaluation γ) :
    (r.bind f).bind g = r.bind (fun x => (f x).bind g) := by
  induction r <;> simp_all [Evaluation.bind]

theorem deliver_bind (r : Evaluation α) (f : α → Evaluation β) (column : Nat)
    (finish : Nat → Except Diagnostic β → Cycle γ) :
    (r.bind f).deliver column finish =
      r.deliver column (fun col out => match out with
        | .error d => finish col (.error d)
        | .ok a => (f a).deliver col finish) := by
  induction r generalizing column <;> simp_all [Evaluation.deliver, Evaluation.bind]

variable {xs rest : Code} {e : Expr} {d : Diagnostic}

theorem failed (vars : Values) (h : operand xs = .error d) : evaluate vars xs = .error d := by
  rw [evaluate, factor, h]; rfl

theorem parsed (vars : Values) (h : operand xs = .ok (e, rest)) :
    evaluate vars xs = (e.eval vars).bind (check rest) := by
  rw [evaluate, factor, h]
  cases rest with
  | nil => rfl
  | cons x tail =>
    cases x with
    | char op =>
      by_cases test : op = '/'
      · have checked : check (.char op :: tail) = fun _ => .error (trailingError (.char op :: tail)) := by
          funext v
          simp [check, operator, test]
        rw [checked]
        cases e <;> simp [read, bind, Except.bind, pure, Except.pure, rejectAfter,
          test, Expr.eval, Evaluation.bind, bind_assoc]
      · simp [read, bind, Except.bind, pure, Except.pure, test]
        unfold check
        simp [operator, test]
    | _ => rfl

theorem operand_spaces (xs : Code) : operand (spaces xs) = operand xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = .char ' '
    · subst x
      simp only [spaces, List.dropWhile_cons, beq_self_eq_true, ite_true]
      conv => rhs; rw [operand]
      exact ih
    simp [spaces, h]

theorem evaluate_spaces (vars : Values) (xs : Code) : evaluate vars (spaces xs) = evaluate vars xs := by
  unfold evaluate
  rw [factor, operand_spaces, ← factor]

theorem plus (vars : Values) (xs : Code) : evaluate vars (.char '+' :: xs) = evaluate vars xs := by
  unfold evaluate
  rw [factor, operand, ← factor]

theorem minus (vars : Values) (xs : Code) :
    evaluate vars (.char '-' :: xs) =
      (evaluate vars xs).bind fun (v, rest) => .ok (v.negate, rest) := by
  cases h : operand xs with
  | error d => rw [failed vars (xs := .char '-' :: xs) (d := d) (by rw [operand, h]; rfl), failed vars h]; rfl
  | ok pair =>
    obtain ⟨e, rest⟩ := pair
    have neg : operand (.char '-' :: xs) = .ok (.negate e, rest) := by rw [operand, h]; rfl
    rw [parsed vars neg, parsed vars h, Expr.eval, bind_assoc, bind_assoc]
    simp only [check, Evaluation.bind]
    split <;> rfl

private theorem spaces_id (xs : Code) : spaces (spaces xs) = spaces xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    by_cases h : t = .char ' '
    · subst t; exact ih
    · simp [spaces, h]

theorem term_spaces (level : Spec.Parser.Level) (xs : Code) :
    Spec.Parser.term level (spaces xs) = Spec.Parser.term level xs := by
  have same : factor (spaces xs) = factor xs := by rw [factor, operand_spaces, ← factor]
  cases level <;> simp only [Spec.Parser.term, same, spaces_id]

theorem full_spaces (vars : Values) (xs : Code) : full vars (spaces xs) = full vars xs := by
  rw [full, expression, term_spaces, spaces_id, ← expression, ← full]

def wrap (kind : Option NumericType) (e : Expr) :=
  match kind with
  | none => e
  | some k => .convert k e

def wrapped (kind : Option NumericType) (args : Code) : Except Diagnostic (Expr × Code) := do
  let (e, rest) ← operand args
  return (wrap kind e, rest)

private theorem unclosed {kind : Option NumericType} (vars : Values) (e : Expr) (d : Diagnostic)
    (h : operand xs = (do
      let arg ← rejectAfter e d
      return (wrap kind arg, []))) :
    evaluate vars xs = (e.eval vars).bind fun _ => .error d := by
  cases e with
  | literal | «variable» => exact failed vars (d := d) h
  | _ =>
    have step := parsed vars (rest := []) (e := wrap kind (.invalidAfter _ d)) h
    rw [step]
    cases kind <;> simp [wrap, Expr.eval, bind_assoc, Evaluation.bind]

private theorem inside {kind : Option NumericType} {ys : Code}
    (vars : Values) (h : operand xs = wrapped kind (.char '(' :: ys)) :
    evaluate vars xs = (full vars ys).bind (close kind) := by
  rw [wrapped, operand] at h
  cases arg : expression ys with
  | error d =>
    rw [arg] at h
    rw [failed vars (xs := xs) (d := d) h, full, arg]
    rfl
  | ok pair =>
    obtain ⟨e, rest⟩ := pair
    rw [arg] at h
    rw [full, arg, read, bind_assoc]
    by_cases closed : ∃ tail, rest = .char ')' :: tail
    · obtain ⟨tail, rfl⟩ := closed
      rw [parsed vars (e := wrap kind e) (rest := spaces tail) h]
      cases kind with
      | none => rfl
      | some k => rw [wrap, Expr.eval, bind_assoc]; rfl
    have err (v : Value) : close kind (v,rest) = .error .syntaxError := by
      cases rest with
      | nil => rfl
      | cons x tail =>
        cases x with
        | char c =>
          have ne : c ≠ ')' := fun eq => closed ⟨_, by rw [eq]⟩
          simp [close, ne]
        | _ => rfl
    simp only [Evaluation.bind, err]
    apply unclosed (kind := kind)
    cases errEq : rejectAfter e .syntaxError <;> cases rest with
    | nil => simp only [bind, Except.bind, pure, Except.pure, errEq] at h ⊢; exact h
    | cons x tail =>
      cases x with
      | char c =>
        have ne : c ≠ ')' := fun eq => closed ⟨_, by rw [eq]⟩
        simp [bind, Except.bind, pure, Except.pure, ne, errEq] at h ⊢
        exact h
      | _ => simp only [bind, Except.bind, pure, Except.pure, errEq] at h ⊢; exact h

theorem paren (vars : Values) (xs : Code) :
    evaluate vars (.char '(' :: xs) = (full vars xs).bind (close none) := by
  apply inside
  unfold wrapped
  cases operand (.char '(' :: xs) <;> rfl

def function : NumericType → Keyword
  | .integer => .cint
  | .single => .csng
  | .double => .cdbl

theorem call (vars : Values) (k : NumericType) {ys : Code}
    (arg : spaces xs = .char '(' :: ys) :
    evaluate vars (.keyword (function k) :: xs) =
      (full vars ys).bind (close (some k)) := by
  apply inside
  rw [← arg, wrapped, operand_spaces]
  cases k <;> simp only [function, operand, arg] <;> rfl

theorem missingParen (vars : Values) (k : NumericType)
    (arg : ∀ ys, spaces xs ≠ .char '(' :: ys) :
    evaluate vars (.keyword (function k) :: xs) = .error .syntaxError := by
  apply failed
  have ne : (spaces xs).head? ≠ some (.char '(') := by
    cases h : spaces xs with
    | nil => simp
    | cons x ys =>
      intro e
      cases e
      exact arg ys h
  cases k <;> simp [function, operand, ne] <;> rfl

theorem single (vars : Values) (xs : Code) :
    (match Spec.Parser.singleExpression xs with
      | .error d => Evaluation.error d
      | .ok e => e.eval vars) =
    (full vars xs).bind fun (v, rest) =>
      if rest.isEmpty then .ok v else .error .syntaxError := by
  rw [Spec.Parser.singleExpression, full]
  cases expression xs with
  | error => rfl
  | ok pair =>
    obtain ⟨e, rest⟩ := pair
    rw [read, bind_assoc]
    cases rest with
    | nil =>
      change e.eval vars = (e.eval vars).bind Evaluation.ok
      generalize e.eval vars = r
      induction r with
      | ok | error => rfl
      | overflow r ih => rw [Evaluation.bind, ← ih]
    | cons x xs =>
      cases e <;> rfl

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
