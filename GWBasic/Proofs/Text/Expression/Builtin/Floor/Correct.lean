import GWBasic.Proofs.Text.Expression.Builtin.Floor.Classify

/-! INT returns integers untouched, floors both MBF types, and rejects strings. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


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
