import GWBasic.Spec.Loops
import GWBasic.Proofs.Interactive.Expression.Semantics

/-! Continuations of the FOR header parser, in the order in which
the interpreter can issue warnings or stop on a bad operand. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open Spec (Code Value Variable Header Evaluation State Response Cursor)

variable {α β : Type}

theorem bindEval (s : State) (p : Cursor) (ev : Evaluation α) (f : α → Evaluation β)
    (k : State → β → Response) :
    Spec.evaluate .terminal s p.line (ev.bind f) k =
      Spec.evaluate .terminal s p.line ev (fun t x => Spec.evaluate .terminal t p.line (f x) k) := by
  induction ev generalizing s with
  | ok | error => rfl
  | overflow _ ih =>
    exact congrArg (Spec.emit "Overflow\r\n") (ih {s with column := 0})
  | divisionByZero _ ih =>
    exact congrArg (Spec.emit "Division by zero\r\n") (ih {s with column := 0})

def stride (x : Variable) (start bound step : Value) :=
  (step.coerceTo x.kind).bind fun v => Evaluation.ok (Header.mk x start bound v)

def withStep (s : State) (x : Variable) (start bound : Value) : Code → Evaluation Header
  | [] => stride x start bound (.integer 1)
  | .keyword .stride :: tail => (Spec.single s.work.vars tail).bind (stride x start bound)
  | _ => .error .syntaxError

def withBound (s : State) (x : Variable) (start : Value) (tail : Code) (bound : Value) :=
  if s.stack.length ≥ Spec.frameLimit then Evaluation.error .memory else withStep s x start bound tail

def limit (s : State) (x : Variable) (start : Value) : Value × Code → Evaluation Header
  | (v,rest) => (v.coerceTo x.kind).bind (withBound s x start rest)

def withStart (s : State) (x : Variable) (tail : Code) (start : Value) :=
  if x.kind == .double then Evaluation.error .typeMismatch
  else (Spec.expression s.work.vars tail).bind (limit s x start)

def initial (s : State) (x : Variable) : Value × Code → Evaluation Header
  | (v,.keyword .to :: tail) => (v.coerceTo x.kind).bind (withStart s x tail)
  | _ => .error .syntaxError

def afterName (s : State) (x : Variable) : Code → Evaluation Header
  | .char '=' :: rhs => (Spec.expression s.work.vars rhs).bind (initial s x)
  | _ => .error .syntaxError

theorem clauses (s : State) (xs : Code) :
    Spec.header s xs = match Spec.variable? xs with
      | none => .error .syntaxError
      | some (name,rest) => afterName s name rest := by
  unfold Spec.header
  cases Spec.variable? xs with
  | none => rfl
  | some pair =>
    rcases pair with ⟨x,rest⟩
    cases rest with
    | nil => rfl
    | cons hd tail =>
      by_cases good : hd = .char '='
      · subst hd
        dsimp only
        rw [afterName]
        apply congrArg (Spec.Evaluation.bind _)
        funext pair
        rcases pair with ⟨v,args⟩
        cases args with
        | nil => rfl
        | cons op args =>
          by_cases eq : op = .keyword .to
          · subst op
            dsimp only
            rw [initial]
            apply congrArg (Spec.Evaluation.bind _)
            funext start
            rw [withStart]
            split
            · rfl
            apply congrArg (Spec.Evaluation.bind _)
            funext pair
            rcases pair with ⟨value,ys⟩
            rw [limit]
            apply congrArg (Spec.Evaluation.bind _)
            funext bound
            rw [withBound]
            split
            · rfl
            cases ys with
            | nil => rfl
            | cons tok rest =>
              by_cases step : tok = .keyword .stride
              · subst tok; rfl
              simp [withStep,step]; rfl
          simp [initial,eq]
      simp [afterName,good]

theorem fullStep (s : State) (x : Variable) (start bound : Value) (xs : Code) :
    withStep s x start bound (.keyword .stride :: xs) =
      (Expression.full s.work.vars xs).bind fun (v,rest) =>
        if rest.isEmpty then stride x start bound v else .error .syntaxError := by
  have eq : Spec.single s.work.vars xs = _ := Expression.single s.work.vars xs
  rw [withStep,eq,Expression.bind_assoc]
  apply congrArg (Evaluation.bind _)
  funext pair
  rcases pair with ⟨v,rest⟩
  cases rest <;> rfl

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
