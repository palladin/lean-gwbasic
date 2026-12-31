import GWBasic.Proofs.Text.Expression.Builtin.Repeat.Choose
import GWBasic.Proofs.Text.Expression.Calls.ByteArgument

/-! MID$ uses one-based source indices and a zero-based count of characters already copied. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame)
open Kraken.AArch64 (MachineData)
open Spec (Datum)
open Interactive.Entry.Flow (size)
open Control.Reference (keep)

variable {s t : CPU.State} {d : MachineData} {n : Nat} {k : Success}

namespace Builtin

open Calls (Slot)

variable {done : Action.Done Datum} {x : String} {i : Word}

namespace Mid

open High (HasByte)
open Literal (Copied)

variable {j count first : Nat} {e : MachineData}

def chars (x : String) (first count : Nat) : List Char := (x.toList.drop (first-1)).take count

theorem length (x : String) (first count : Nat) :
    (chars x first count).length = min count (x.length - (first-1)) := by
  simp [chars,String.length_toList]

theorem slice (x : String) (first count : Nat) :
    ((x.drop (first-1)).take count).copy = String.ofList (chars x first count) := by
  exact (String.ofList_toList (s := ((x.drop (first-1)).take count).copy)).symm.trans
    (congrArg String.ofList (by rw [String.Slice.toList_copy_take,String.toList_copy_drop];rfl))

structure Span (n : Nat) (i : Word) (x : String) (first count j : Nat)
    (s : CPU.State) (d : MachineData) : Prop where
  older : i.toNat < n
  src : StringAt d i x
  small : n < 256
  slot : Literal.Slot n s
  pos : 0 < first
  bound : first ≤ 255
  amount : count ≤ 255
  done : j ≤ (chars x first count).length
  copied : Copied d n ((chars x first count).take j)
  pointer : s.get .X19 = address i
  cursor : s.get .X20 = .ofNat 64 (first+j)
  requested : s.get .X21 = .ofNat 64 count
  len : s.get .X22 = .ofNat 64 x.length
  index : s.get .X3 = .ofNat 64 j

theorem Span.keep (h : Span n i x first count j s d) (fr : Frame s t []) (k : CPU.PreservesUpper d e) :
    Span n i x first count j t e := by
  have := h.amount
  refine ⟨h.older,h.src.keep k,h.small,h.slot.keep fr,h.pos,h.bound,h.amount,h.done,
    h.copied.keep h.small (by rw [List.length_take,length];omega) k,?_,?_,?_,?_,?_⟩ <;>
    rw [fr.reg _ (by decide)] <;> first | exact h.pointer | exact h.cursor | exact h.requested | exact h.len | exact h.index

theorem Span.read (h : Span n i x first count j s d) (lt : j < (chars x first count).length) :
    HasByte d (address i + .ofNat 64 (first+j)) (chars x first count)[j].toNat.toUInt8 := by
  have size := lt
  rw [length] at size
  have := h.pos
  have data := h.src.chars (first-1+j) (by simp [Variables.chars,String.length_toList];omega)
  simp only [Variables.chars,List.getElem_map] at data
  rw [show first-1+j+1 = first+j by omega] at data
  simp only [chars,List.getElem_take,List.getElem_drop]
  exact data

end Mid
end Builtin
end GWBasic.Proofs.Text.Expression
