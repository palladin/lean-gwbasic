import GWBasic.Proofs.Text.Print.Iteration

/-! The closing parenthesis must be present before the operand is converted. SPC behaves like a trailing separator even when the count is zero. -/

namespace GWBasic.Proofs.Text.Print

open Core
open Spec (Code Datum Token spaces)
open Spec.Session (perform lift)
open Expression (args rest)
variable {w : Spec.Workspace} {env : Runtime} {pending : Spec.Pending}
  {loc : Option Nat} {cols col i : Nat} {xs ys tail raw : Code} {trailing : Bool}
  {steps : List Nat} {k : Action.Done Unit} {st : Spec.State}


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
