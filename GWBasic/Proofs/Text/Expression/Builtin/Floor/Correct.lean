import GWBasic.Proofs.Text.Expression.Builtin.Floor.Classify

/-! INT returns integers untouched, floors both MBF types, and rejects strings. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas)
open Kraken.AArch64 (MachineState XReg)
open Statement (Fragment body)
open Control (Correction)
open Spec (Code Datum)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs : Code} {P : Invariant} {last : Nat} {n : Nat} {v : Datum} {pending : Spec.Pending}
  {st : Stack}

namespace Builtin

variable {rs : List XReg} {f : Fn} {c : Context st dst f} {target : Int64}
  {done : Action.Done Datum}

namespace Floor

theorem body (repair : Correction P) : Unary P .int := by
  intro w shadow env r loc lines last target dst st n xs s m v gas c pending done h val _ enough cont
  cases val.result with
  | num held =>
    obtain ⟨j,rfl⟩ := splitGas gas 365
    obtain ⟨g,t,u,le,fr,last',value,ku,eq⟩ := numeric h.machine held j
    rw [eq]
    exact cont (Waiting.ofTop h fr last' (.upper ku) (by omega) (by omega))
      ⟨Returned.num value,fun _ e => nomatch e⟩ (by omega)
  | str tag slot =>
    obtain ⟨j,rfl⟩ := splitGas gas 2
    have path := steps% L.floorValue .. L.floorValue_4 from s
    rw [ite_eq_left (by rw [Entry.compared_eq,tag];decide)] at path
    obtain ⟨g,u,le,last',ku,eq⟩ := h.machine.walk path j
    have top := h.move (Frame.refl.cmp (rs := [])) last' ku
    rw [eq]
    exact top.active.fail repair .typeMismatch pending (by unfold budget at enough;omega)

theorem correct (repair : Correction P) : Operation P .int :=
  unary repair rfl (body repair)

end Floor
end Builtin
end GWBasic.Proofs.Text.Expression
