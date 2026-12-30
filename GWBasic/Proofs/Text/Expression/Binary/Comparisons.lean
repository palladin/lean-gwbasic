import GWBasic.Proofs.Text.Expression.Binary.Compare

/-! The first comparison sign determines which following signs
can combine with it, even when separated by spaces. -/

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

theorem lt (h : Input r (.char '<'::xs)) : Decoded r (.char '<'::xs) := by
  have tokens := h.toTail.toTokens.tail.rest
  by_cases equal : head (spaces xs) = 61
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '='::ys := Control.Path.symbol tokens equal
    exact pair h .le1 e
  by_cases greater : head (spaces xs) = 62
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '>'::ys := Control.Path.symbol tokens greater
    exact pair h .ne1 e
  apply comparison h .lt
  rintro ⟨_,sign,ne⟩
  change head (spaces xs) ≠ 60 at ne
  rcases sign with a | a | a <;> contradiction

theorem eq (h : Input r (.char '='::xs)) : Decoded r (.char '='::xs) := by
  have tokens := h.toTail.toTokens.tail.rest
  by_cases less : head (spaces xs) = 60
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '<'::ys := Control.Path.symbol tokens less
    exact pair h .le2 e
  by_cases greater : head (spaces xs) = 62
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '>'::ys := Control.Path.symbol tokens greater
    exact pair h .ge2 e
  apply comparison h .eq
  rintro ⟨_,sign,ne⟩
  change head (spaces xs) ≠ 61 at ne
  rcases sign with a | a | a <;> contradiction

theorem gt (h : Input r (.char '>'::xs)) : Decoded r (.char '>'::xs) := by
  have tokens := h.toTail.toTokens.tail.rest
  by_cases less : head (spaces xs) = 60
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '<'::ys := Control.Path.symbol tokens less
    exact pair h .ne2 e
  by_cases equal : head (spaces xs) = 61
  · obtain ⟨ys,e⟩ : ∃ ys, spaces xs = .char '='::ys := Control.Path.symbol tokens equal
    exact pair h .ge1 e
  apply comparison h .gt
  rintro ⟨_,sign,ne⟩
  change head (spaces xs) ≠ 62 at ne
  rcases sign with a | a | a <;> contradiction

end Binary

end GWBasic.Proofs.Text.Expression
