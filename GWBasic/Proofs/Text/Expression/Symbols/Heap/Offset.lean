import GWBasic.Proofs.Text.Expression.Symbols.Heap.Index

/-! Relate the specification’s stride loop to the two subscript fields checked by the assembly. -/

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


abbrev bad := Spec.Error.message "Subscript out of range"

def fromOffset (ans : Option Nat) : Spec.Action Nat := match ans with
  | none => throw bad
  | some i => pure i

theorem singleIndex (name : Symbol) (cells : Array Datum) (i a : Nat) :
    Binding.offset ⟨name,[a],cells⟩ [i] = fromOffset (offset [i] [a]) := by
  by_cases lt : i < a
  · have ne := Nat.not_le.mpr lt
    simp [offset,linear,sub,extent,fromOffset,Binding.offset,lt,ne,List.forIn_cons,Std.toStream,Std.Stream.next?]
  have ge := Nat.le_of_not_gt lt
  simp [offset,sub,extent,fromOffset,Binding.offset,lt,ge,List.forIn_cons,Std.toStream,Std.Stream.next?]

theorem matrixIndex (name : Symbol) (cells : Array Datum) (i j a b : Nat) :
    Binding.offset ⟨name,[a,b],cells⟩ [i,j] = fromOffset (offset [i,j] [a,b]) := by
  by_cases x : i < a <;> by_cases y : j < b
  all_goals
    simp [offset,linear,sub,extent,fromOffset,Binding.offset,x,y,List.forIn_cons,Std.toStream,Std.Stream.next?,
      show i ≥ a ↔ ¬i < a from Nat.not_lt.symm, show j ≥ b ↔ ¬j < b from Nat.not_lt.symm]

theorem specOffset (rank : row.dimensions.length ≤ 2) (bounds : Indices ix) :
    row.offset ix = fromOffset (offset ix row.dimensions) := by
  by_cases same : ix.length = row.dimensions.length
  case neg =>
    rw [Binding.offset,offset,ite_eq_left same,ite_eq_left (bne_iff_ne.mpr same)]
    rfl
  obtain ⟨name,dims,cells⟩ := row
  change dims.length ≤ 2 at rank
  change ix.length = dims.length at same
  rcases shortList rank with rfl|⟨a,rfl⟩|⟨a,b,rfl⟩ <;>
    rcases shortList bounds.1 with rfl|⟨i,rfl⟩|⟨i,j,rfl⟩
  all_goals try simp at same
  · rfl
  · exact singleIndex ..
  · exact matrixIndex ..

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
