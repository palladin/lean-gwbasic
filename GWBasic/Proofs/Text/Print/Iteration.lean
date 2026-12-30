import GWBasic.Proofs.Text.Print.Items

/-! Reassociate the action binds so each machine branch has the continuation dictated by the original PRINT list. -/

namespace GWBasic.Proofs.Text.Print

open Core
open Spec (Code Datum Token spaces)
open Spec.Session (perform lift)
open Expression (args rest)
variable {w : Spec.Workspace} {env : Runtime} {pending : Spec.Pending}
  {loc : Option Nat} {cols col i : Nat} {xs ys tail raw : Code} {trailing : Bool}
  {steps : List Nat} {k : Action.Done Unit} {st : Spec.State}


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

end GWBasic.Proofs.Text.Print
