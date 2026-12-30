import GWBasic.Proofs.Text.Action
import GWBasic.Proofs.Spec.Numeric

/-! Factor CLS into the expression, its checked integer conversion,
the optional comma and the effect on the page. Errors stop the
remaining steps but preserve every effect of the expression. -/

namespace GWBasic.Proofs.Text.Screen.Cls

open Core
open Spec (Action ActionState Environment Error Code Datum Value spaces)
open Spec.Session (perform Transition sendError lift)
open GWBasic.Proofs.Text.Action (Done)

variable {s : Spec.State} {env : Environment} {loc : Option Nat} {xs ys : Code}

def rejected (env : Environment) (s : Spec.State) (loc : Option Nat) (d : Spec.Diagnostic) :=
  lift env (Spec.report .terminal s loc d)

def redraw (loc : Option Nat) (k : Done Unit) (e : Environment) (st : Spec.State)
    (mode : Nat) (tail : Code) :=
  let finish := fun v => if tail.isEmpty then k e v () else rejected e v loc .syntaxError
  if mode == 1 then finish st else
  let next := finish {st with column := 0}
  if e.keyBar then clear next else Spec.emit "\x1b[2J\x1b[H" next

def applyMode (loc : Option Nat) (k : Done Unit) (e : Environment) (st : Spec.State)
    (mode : Nat) : Code → Transition
  | [] => redraw loc k e st mode []
  | .char ',' :: more => redraw loc k e st mode (spaces more)
  | _ => rejected e st loc .illegal

def checked (loc : Option Nat) (k : Done Unit) (e : Environment) (st : Spec.State)
    (rest : Code) (z : Int16) :=
  if 0 ≤ z.toInt ∧ z.toInt ≤ 2 then applyMode loc k e st z.toInt.toNat rest
  else rejected e st loc .illegal

def integer (loc : Option Nat) (k : Done Unit) (e : Environment) (st : Spec.State)
    (rest : Code) (v : Value) :=
  match v.convert .integer with
  | some (.integer z) => checked loc k e st rest z
  | _ => rejected e st loc .overflow

def result (loc : Option Nat) (k : Done Unit) (e : Environment) (st : Spec.State) :
    Datum × Code → Transition
  | (.str _, _) => rejected e st loc .typeMismatch
  | (.num v, rest) => integer loc k e st rest v

def trailing (p : Nat × Code) : Action Unit := do
  let tail ← match p.2 with
    | [] => pure []
    | .char ',' :: more => pure (spaces more)
    | _ => throw (.basic .illegal)
  unless p.1 == 1 do
    if (← Spec.Action.environment).keyBar then Spec.Action.request .clearScreen
    else Spec.Action.write "\x1b[2J\x1b[H"
    Spec.Action.setColumn 0
  Spec.Action.expect tail.isEmpty

theorem trailing_ok (mode : Nat) (k : Done Unit) :
    perform .terminal s loc env (trailing (mode,xs)) k = applyMode loc k env s mode xs := by
  let final : Code → Action Unit := fun tail => do
    unless mode == 1 do
      if (← Spec.Action.environment).keyBar then Spec.Action.request .clearScreen
      else Spec.Action.write "\x1b[2J\x1b[H"
      Spec.Action.setColumn 0
    Spec.Action.expect tail.isEmpty
  have done : ∀ tail, perform .terminal s loc env (final tail) k = redraw loc k env s mode tail := by
    intro tail
    rcases env with ⟨_,_,_,_,_,bar⟩
    unfold final redraw
    cases a : mode == 1 <;> cases b : tail.isEmpty <;> cases bar <;> rfl
  cases xs with
  | nil => exact done []
  | cons t xs =>
    by_cases h : t = .char ','
    · subst t;exact done (spaces xs)
    · rw [applyMode]
      · cases t <;> try rfl
        rename_i c
        have ne : c ≠ ',' := fun bad => h (by rw [bad])
        simp [trailing,ne]
        rfl
      · intro bad;contradiction
      · intro d eq;cases eq;contradiction

theorem number_ok (v : Value) (k : Done Unit) :
    perform .terminal s loc env (do pure (← (Datum.num v).natural 2, xs))
      (fun e st p => perform .terminal st loc e (trailing p) k) =
        integer loc k env s xs v := by
  rw [Action.bind]
  unfold Datum.natural Datum.integer
  simp only [Action.bind, Datum.number, Action.pure, integer]
  cases eq : v.convert .integer with
  | none => rfl
  | some n =>
    have kind := converted_kind eq
    cases n with
    | integer z =>
      simp only [Action.pure,checked, Spec.Action.expect,Bool.and_eq_true,decide_eq_true_eq,
        show ((2 : Nat) : Int) = 2 from rfl]
      by_cases good : 0 ≤ z.toInt ∧ z.toInt ≤ 2
      · rw [ite_eq_left good,ite_eq_left good,Action.pure]
        exact trailing_ok _ _
      · rw [ite_eq_right good,ite_eq_right good]
        rfl
    | _ => contradiction

theorem argument (k : Done Unit) :
    perform .terminal s loc env (Spec.Text.cls s.work xs) k =
      match xs with
      | [] | .char ',' :: _ => applyMode loc k env s 0 xs
      | _ => perform .terminal s loc env (Spec.Expression.read s.work xs) (result loc k) := by
  unfold Spec.Text.cls
  split
  · exact trailing_ok (s := s) (loc := loc) (env := env) (xs := []) 0 k
  · rename_i tail
    exact trailing_ok (s := s) (loc := loc) (env := env) (xs := .char ',' :: tail) 0 k
  · rw [Action.bind]
    split <;> try contradiction
    · rename_i no
      exact False.elim (no _ rfl)
    congr 1
    funext e st p
    obtain ⟨v,tail⟩ := p
    cases v with
    | str => rfl
    | num n =>
      have h := number_ok (s := st) (loc := loc) (env := e) (xs := tail) n k
      rw [Action.bind] at h
      dsimp only
      rw [Action.bind]
      exact h

end GWBasic.Proofs.Text.Screen.Cls
