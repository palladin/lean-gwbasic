import GWBasic.Proofs.Text.Expression.Symbols.Heap.Search

/-! Express the scalar, vector and matrix cases in the same column-major address calculation. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}


abbrev sub (ix : List Nat) (i : Nat) := ix[i]?.getD 0
abbrev extent (dims : List Nat) (i : Nat) := dims[i]?.getD 1
abbrev linear (ix dims : List Nat) := sub ix 0 + sub ix 1 * extent dims 0

def offset (ix dims : List Nat) : Option Nat :=
  if ix.length ≠ dims.length then none
  else if sub ix 0 < extent dims 0 ∧ sub ix 1 < extent dims 1 then some (linear ix dims) else none

theorem shortList {ls : List Nat} (h : ls.length ≤ 2) :
    ls = [] ∨ (∃ i, ls = [i]) ∨ (∃ i j, ls = [i,j]) := by
  match ls with
  | [] => exact .inl rfl
  | [i] => exact .inr (.inl ⟨i,rfl⟩)
  | [i,j] => exact .inr (.inr ⟨i,j,rfl⟩)
  | _::_::_::_ => simp at h

theorem product (h : dims.length ≤ 2) : dims.prod = extent dims 0 * extent dims 1 := by
  rcases shortList h with rfl|⟨i,rfl⟩|⟨i,j,rfl⟩ <;> simp [extent]

theorem within (rec : Record s row older)
    (ok : sub ix 0 < extent row.dimensions 0 ∧ sub ix 1 < extent row.dimensions 1) :
    linear ix row.dimensions < row.cells.size := by
  rw [rec.fields.2.2.2.2.2.1,product rec.fields.2.2.2.1]
  have lt := Nat.mul_le_mul_right (extent row.dimensions 0) ok.2
  rw [Nat.succ_mul,Nat.mul_comm (extent row.dimensions 1)] at lt
  unfold linear
  omega

theorem sub_bound (h : Indices ix) (i : Nat) : sub ix i ≤ 32767 := by
  unfold sub
  cases e : ix[i]? with
  | none => exact Nat.zero_le _
  | some a => exact h.2 _ (List.mem_of_getElem? e)

theorem extent_bound (rec : Record s row older) (i : Nat) : extent row.dimensions i ≤ 32768 := by
  unfold extent
  cases e : row.dimensions[i]? with
  | none => exact show 1 ≤ 32768 by decide
  | some a => exact (rec.fields.2.2.2.2.1 _ (List.mem_of_getElem? e)).2

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
