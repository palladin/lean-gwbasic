import GWBasic.Spec.Commands
import GWBasic.Proofs.Core.Program

/-! Interpret typed actions one at a time. On failure the handler
receives the column and environment at the error site. Every request
made before the failure remains in the effect tree. -/

namespace GWBasic.Proofs.Text.Action

open Core
open Spec (Action ActionState Environment Error)
open Spec.Session (perform Transition sendError)

abbrev Done (α : Type) := Environment → Spec.State → α → Transition

variable {α β : Type} {s : Spec.State} {env : Environment} {loc : Option Nat} {dev : Device}

theorem bind (x : Action α) (f : α → Action β) (k : Done β) :
    perform dev s loc env (x >>= f) k =
      perform dev s loc env x (fun e t a => perform dev t loc e (f a) k) := by
  unfold perform
  change Freer.bind (Freer.bind (x.run ⟨s.column,env⟩) _) _ = _
  rw [show ∀ {α β γ : Type} (x : Freer Effect α) (f : α → Freer Effect β) (g : β → Freer Effect γ),
        Freer.bind (Freer.bind x f) g = Freer.bind x (fun a => Freer.bind (f a) g)
      from fun x f g => bind_assoc x f g]
  congr 1
  funext a
  obtain ⟨v,st⟩ := a
  cases v <;> rfl

theorem pure (a : α) (k : Done α) :
    perform dev s loc env (Pure.pure a) k = k env s a := rfl

theorem throw (err : Error) (k : Done α) :
    perform dev s loc env (MonadExceptOf.throw err) k = sendError dev s loc env err := rfl

theorem request (op : Effect α) (k : Done α) :
    perform dev s loc env (Spec.Action.request op) k =
      Freer.impure op (fun a => k env s a) := rfl

theorem write (text : String) (k : Done Unit) :
    perform dev s loc env (Spec.Action.write text) k =
      output text.toUTF8.data.toList (k env s ()) := by
  unfold perform Spec.Action.write output
  induction text.toUTF8.data.toList with
  | nil => rfl
  | cons b bs ih => exact congrArg (Freer.impure (.writeByte b)) (funext fun _ => ih)

theorem modifyEnv (f : Environment → Environment) (k : Done Unit) :
    perform dev s loc env (Spec.Action.updateEnv f) k = k (f env) s () := rfl

theorem environment (k : Done Environment) :
    perform dev s loc env Spec.Action.environment k = k env s env := rfl

theorem setColumn (n : Nat) (k : Done Unit) :
    perform dev s loc env (Spec.Action.setColumn n) k = k env {s with column := n} () := rfl

end GWBasic.Proofs.Text.Action
