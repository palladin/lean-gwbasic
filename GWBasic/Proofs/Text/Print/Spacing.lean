import GWBasic.Proofs.Text.Print.Items

namespace GWBasic.Proofs.Text.Print

open Core
open Spec (Code Datum spaces)
open Spec.Session (perform lift)

variable {w : Spec.Workspace} {env : Runtime} {pending : Spec.Pending} {loc : Option Nat}
  {cols i : Nat} {xs ys tail raw : Code} {trailing : Bool} {steps : List Nat} {k : Action.Done Unit}
  {st : Spec.State}

/-! Reassociate the action binds so each machine branch has the continuation dictated by the original PRINT list. -/

def finish (cols : Nat) (out : Fields) : Spec.Action Unit := do
  match out.1 with
  | some u => return u
  | none =>
    Spec.Action.expect out.2.1.isEmpty
    unless out.2.2 do Spec.Text.endPrint cols

def again (w : Spec.Workspace) (cols : Nat) (steps : List Nat) (out : Fields) : Spec.Action Unit := do
  let next ← forIn steps out (item w cols)
  finish cols next

def next (w : Spec.Workspace) (cols : Nat) (steps : List Nat) (loc : Option Nat)
    (k : Action.Done Unit) : Action.Done (ForInStep Fields) :=
  fun e st v => match v with
    | .done out => perform .terminal st loc e (finish cols out) k
    | .yield out => perform .terminal st loc e (again w cols steps out) k

theorem step :
    perform .terminal st loc env (loop w cols (i::steps) xs trailing) k =
      perform .terminal st loc env (item w cols i (none,xs,trailing)) (next w cols steps loc k) := by
  rw [loop,List.forIn_cons,Action.bind,Action.bind]
  congr 1
  funext e s which
  cases which with
  | done => rfl
  | yield => rw [next,again,Action.bind];rfl

theorem empty :
    perform .terminal st loc env (loop w cols steps [] trailing) k =
      if trailing then k env st () else perform .terminal st loc env (Spec.Text.endPrint cols) k := by
  cases steps with
  | nil => cases trailing <;> rfl
  | cons i steps =>
    rw [step]
    cases trailing <;> rfl

def resume (w : Spec.Workspace) (cols : Nat) (steps : List Nat) (loc : Option Nat)
    (k : Action.Done Unit) (xs : Code) (trailing : Bool) : Action.Done Unit :=
  fun e st _ => perform .terminal st loc e (loop w cols steps xs trailing) k

def textOf : Datum → String
  | .str text => text
  | .num v => v.text

def value (w : Spec.Workspace) (cols : Nat) (steps : List Nat) (loc : Option Nat)
    (k : Action.Done Unit) : Expression.Success :=
  fun e st pair => perform .terminal st loc e (Spec.Text.row cols (textOf pair.1))
    (resume w cols steps loc k pair.2 false)

theorem ordinary :
    perform .terminal st loc env (regular w cols xs) (next w cols steps loc k) =
      perform .terminal st loc env (Spec.Expression.read w xs) (value w cols steps loc k) := by
  rw [regular,Action.bind]
  congr 1
  funext e s pair
  rcases pair with ⟨v,ys⟩
  cases v with
  | str => rw [Action.bind];rfl
  | num =>
    rw [Action.bind,column]
    simp only [show (Device.terminal == Device.file) = false from rfl,Bool.false_and,
      Bool.false_eq_true,ite_false,Action.bind]
    rfl

/-! The closing parenthesis must be present before the operand is converted. SPC behaves like a trailing separator even when the count is zero. -/

def spaced (w : Spec.Workspace) (cols : Nat) (steps : List Nat) (loc : Option Nat)
    (k : Action.Done Unit) (more : Code) : Action.Done Nat :=
  fun e st count => perform .terminal st loc e (Spec.Text.row cols (String.ofList (List.replicate count ' ')))
    (resume w cols steps loc k (spaces more) true)

def countSpaces (w : Spec.Workspace) (cols : Nat) (steps : List Nat) (loc : Option Nat)
    (k : Action.Done Unit) : Expression.Success :=
  fun e st pair => match pair.2 with
    | .char ')' :: more => perform .terminal st loc e (pair.1.natural 255) (spaced w cols steps loc k more)
    | _ => lift e (Spec.report .terminal st loc .syntaxError)

def spacesCall (w : Spec.Workspace) (cols : Nat) (steps : List Nat) (loc : Option Nat)
    (k : Action.Done Unit) (env : Runtime) (pending : Spec.Pending) (xs : Code) :=
  match xs with
  | .char '(' :: raw => perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw)
      (countSpaces w cols steps loc k)
  | _ => lift env (Spec.report .terminal (env.state w pending) loc .syntaxError)

theorem spacing (id : Spec.identifier xs = ("SPC",tail)) :
    perform .terminal (env.state w pending) loc env (content w cols xs) (next w cols steps loc k) =
      spacesCall w cols steps loc k env pending (spaces tail) := by
  simp only [content,id]
  split
  · rename_i _ eq; exact False.elim ((by decide : "SPC" ≠ "USING") (Prod.mk.inj eq).1)
  split
  case h_1 =>
    rename_i raw eq
    rw [eq,spacesCall,Action.bind]
    congr 1
    funext e s pair
    obtain ⟨v,ys⟩ := pair
    dsimp only [countSpaces]
    split
    · rename_i val more eq
      cases eq
      rw [Action.bind]
      congr 1
      funext a t n
      rw [Action.bind];rfl
    · rename_i no
      split
      · exact False.elim (no _ _ rfl)
      · rfl
  · rw [spacesCall]
    · rfl
    · assumption

theorem usingMask (id : Spec.identifier xs = ("USING",tail)) :
    perform .terminal st loc env (content w cols xs) (next w cols steps loc k) =
      perform .terminal st loc env (Spec.Text.printUsing w cols tail) k := by
  simp only [content,id,Action.bind,Action.pure]
  rfl

theorem plain (notUsing : (Spec.identifier xs).1 ≠ "USING")
    (notSpc : (Spec.identifier xs).1 ≠ "SPC") :
    perform .terminal st loc env (content w cols xs) (next w cols steps loc k) =
      perform .terminal st loc env (Spec.Expression.read w xs) (value w cols steps loc k) := by
  unfold content
  split
  · rename_i tail eq;exact False.elim (notUsing (by rw [eq]))
  split
  · rename_i tail eq;exact False.elim (notSpc (by rw [eq]))
  exact ordinary

end GWBasic.Proofs.Text.Print
