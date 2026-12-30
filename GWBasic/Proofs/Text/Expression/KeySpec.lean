import GWBasic.Proofs.Text.Expression.Word
import GWBasic.Proofs.Text.Expression.KeyResult
import GWBasic.Proofs.Text.Action

/-! Parsing the spelling of INKEY$ on the source side. The dollar
sign is required before any effect, even when the argument is invalid. -/

namespace GWBasic.Proofs.Text.Expression

open Core
open Interactive.Entry.Flow (splitArgs split_spaces)
open Spec (Code Token spaces Datum)
open Spec.Session (perform lift)
open Record (unpack)
open Control (Tokens)
open Screen (Aligned)
open Statement (spelling)

variable {w : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {xs ys : Code} {pending : Spec.Pending}

abbrev args (xs : Code) := (splitArgs (unpack xs)).1
abbrev rest (xs : Code) := (splitArgs (unpack xs)).2

def inkey (xs : Code) : Spec.Action (Datum × Code) := do
  let .char '$' :: tail := xs | throw (.basic .syntaxError)
  match ← Spec.Action.request .pollKey with
  | .idle => return (.str "", spaces tail)
  | .closed => throw .closed
  | .byte b => return (.str (String.singleton (Char.ofNat b.toNat)), spaces tail)

abbrev key := Token.char (Char.ofNat 209)

theorem keySpec (valid : Tokens (key :: xs)) (align : Aligned (key :: xs)) (n : Nat) :
    Spec.Expression.primary w (n+1) (args (key :: xs)) = inkey (args (spaces xs)) := by
  have name : Spec.identifier (spelling "INKEY" ++ args xs) = ("INKEY",args xs) :=
    (marker_name valid align (by decide)).1
  have trim : args (spaces xs) = spaces (args xs) := by
    rw [args,←valid.tail.source,split_spaces]
  rw [trim]
  have src : spelling "INKEY" ++ args xs =
      Token.char 'I' :: (.char 'N' :: .char 'K' :: .char 'E' :: .char 'Y' :: args xs) := rfl
  change Spec.Expression.primary w (n+1) (spelling "INKEY" ++ args xs) = _
  rw [src] at name ⊢
  rw [Spec.Expression.primary]
  · simp only [name]
    rfl
  all_goals simp

theorem keyPoll (k : Action.Done (Datum × Code)) (xs : Code) :
    perform .terminal (env.state w pending) loc env (inkey (.char '$' :: xs)) k =
      .impure .pollKey (fun
        | .closed => .pure (.done (.ok ()))
        | .idle => k env (env.state w pending) (.str "",spaces xs)
        | .byte b => k env (env.state w pending) (.str (String.singleton (Char.ofNat b.toNat)),spaces xs)) := by
  change Freer.impure _ _ = _
  apply congrArg (Freer.impure Effect.pollKey)
  funext r
  cases r <;> rfl

theorem keySyntax (k : Action.Done (Datum × Code)) (no : ∀ ys, xs ≠ .char '$' :: ys) :
    perform .terminal (env.state w pending) loc env (inkey xs) k =
      lift env (Spec.report .terminal (env.state w pending) loc .syntaxError) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases x with
    | char d =>
      have ne : d ≠ '$' := by intro e;subst d;exact no xs rfl
      rw [inkey]
      · rfl
      · exact no
    | _ => rfl

end GWBasic.Proofs.Text.Expression
