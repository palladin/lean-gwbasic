import GWBasic.Proofs.Text.Expression.Binary.Simple

/-! AND and OR occupy one byte each. The source identifier must end
at the same position, including when a digit or space follows. -/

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

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}


theorem andBits (h : Input r (.char (Char.ofNat 238) :: xs)) :
    Decoded r (.char (Char.ofNat 238) :: xs) := by
  have name : Spec.identifier (args (.char (Char.ofNat 238) :: xs)) = ("AND",args xs) :=
    (marker_name h.toTail.toTokens h.aligned (by decide)).1
  obtain ⟨k,target,cs,ok,start⟩ := h.aligned
  have aligned := Screen.following (target := target) (k := k) ok [] start.symm
    (by decide : 126 < (Char.ofNat 238).toNat)
  have shape : Shape .code (Statement.spelling "AND" ++ unpack xs) := h.shape
  have tail : Tail r xs := h.toTail.drop shape.step.step.step
  have eq : args (.char (Char.ofNat 238) :: xs) = Statement.spelling "AND" ++ args xs := rfl
  have used := consumedChar h.toTail.toTokens (by rw [eq,List.length_append];simp [Statement.spelling]) rfl
  refine single (op := .andBits) tail.toTokens ⟨tail.spaced,aligned.spaces,space_free _⟩ used ?_
    rfl rfl (by decide) rfl
  rw [Incoming.unroll _ (by intro t;rw [eq];simp [Statement.spelling])]
  change Incoming.bits (args (.char (Char.ofNat 238) :: xs)) = _
  rw [Incoming.bits,name];rfl

theorem orBits (h : Input r (.char (Char.ofNat 239) :: xs)) :
    Decoded r (.char (Char.ofNat 239) :: xs) := by
  have name : Spec.identifier (args (.char (Char.ofNat 239) :: xs)) = ("OR",args xs) :=
    (marker_name h.toTail.toTokens h.aligned (by decide)).1
  obtain ⟨k,target,cs,ok,start⟩ := h.aligned
  have aligned := Screen.following (target := target) (k := k) ok [] start.symm
    (by decide : 126 < (Char.ofNat 239).toNat)
  have shape : Shape .code (Statement.spelling "OR" ++ unpack xs) := h.shape
  have tail : Tail r xs := h.toTail.drop shape.step.step
  have eq : args (.char (Char.ofNat 239) :: xs) = Statement.spelling "OR" ++ args xs := rfl
  have used := consumedChar h.toTail.toTokens (by rw [eq,List.length_append];simp [Statement.spelling]) rfl
  refine single (op := .orBits) tail.toTokens ⟨tail.spaced,aligned.spaces,space_free _⟩ used ?_
    rfl rfl (by decide) rfl
  rw [Incoming.unroll _ (by intro t;rw [eq];simp [Statement.spelling])]
  change Incoming.bits (args (.char (Char.ofNat 239) :: xs)) = _
  rw [Incoming.bits,name];rfl

end Binary

end GWBasic.Proofs.Text.Expression
