import GWBasic.Proofs.Text.Expression.Builtin.FirstByte

/-! ASC signals an illegal call for the empty string and returns exactly the first byte otherwise. -/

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


verify_text L.asciiCode .. L.asciiCode

theorem asciiBody (repair : Correction P) : StringBody P .asc textpc%L.asciiCode_4 := by
  intro w shadow env r loc lines last target dst st n xs s m x i gas c pending done h slot ptr _ enough cont
  obtain ⟨j,rfl⟩ := splitGas gas 6
  obtain ⟨q,b,fr,top,atB,eq⟩ := nonempty h slot ptr (j+4)
  rw [eq]
  have source : Spec.Expression.unary Fn.asc.name (.str x) =
      match x.toList.head? with
      | none => throw (Spec.Error.basic .illegal)
      | some ch => (pure (Datum.int ch.toNat) : Spec.Action Datum) := by
    change (do
      let some ch := x.toList.head? | throw (Spec.Error.basic .illegal)
      return Datum.int ch.toNat : Spec.Action Datum) = _
    cases x.toList.head? <;> rfl
  rw [source]
  cases chars : x.toList with
  | nil =>
    rw [chars,ite_eq_left rfl] at top
    exact top.active.fail repair .illegal pending (by unfold budget at enough;omega)
  | cons ch cs =>
    rw [chars,ite_eq_right (by simp)] at top
    have byte := slot.bytes ch (by simp [chars])
    obtain ⟨d,hd,kd,read⟩ := firstByte top atB ((fr.reg _ (by decide)).trans ptr) .X17 chars (j+3)
    let t := q.put .X17 (CPU.widen ch.toNat.toUInt8)
    have f : Frame q t [.X17] := Frame.refl.put (by decide)
    have val : t.get .X17 = .ofNat 64 ch.toNat := by
      unfold t
      rw [get_put,ite_eq_left rfl]
      exact widen _ (by omega)
    obtain ⟨z,u,last',value,step⟩ := integer (top.move f hd kd) val (by omega) j
    rw [read,step]
    exact cont last' value (by omega)

theorem ascii (repair : Correction P) : Operation P .asc :=
  unary repair rfl (string (f := .asc) (next := textpc%L.asciiCode_4) repair
    (.inl rfl) (fun s => textstep%L.asciiCode s) (asciiBody repair))

end Builtin

end GWBasic.Proofs.Text.Expression
