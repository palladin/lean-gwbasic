import GWBasic.Proofs.Text.Expression.Binary.Simple

/-! AND and OR occupy one byte each. The source identifier must end
at the same position, including when a digit or space follows. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry.Flow (Shape space_free)
open Statement (Fragment)
open Control (Tail)
open Spec (Code spaces)
open Record (unpack)

variable {t : CPU.State} {r : Fragment} {xs : Code} {k : Success}

namespace Binary

open Spec.Expression (Infix)

variable {op : Infix} {tail : Code}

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
