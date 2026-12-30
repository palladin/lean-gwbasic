import GWBasic.Proofs.Text.Expression.Symbols.Heap.Record

/-! A valid array index selects a cell of exactly the width saved in the header. -/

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


open Interactive.Entry.Packed renaming bytes → count

theorem size_num {v' : NumericType} (kind : sym.kind = some v') : sym.size = count v' := by
  rw [Symbol.size,kind]
  cases v' <;> rfl

theorem payload (data : Variables.cell (view s) i sym v) (lo : 1024 ≤ i)
    (hi : i + sym.size ≤ 61324) :
    typeOf v = sym.kind ∧ Cell s i v := by
  cases v with
  | num x =>
    obtain ⟨kind,buf⟩ := data
    rw [size_num kind] at hi
    refine ⟨kind.symm,.num (by omega) (memory buf lo ?_)⟩
    rw [Entry.Packed.size,storageValue_kind]
    omega
  | str x =>
    obtain ⟨kind,len,bytes,buf⟩ := data
    rw [show sym.size = 256 by simp [Symbol.size,kind]] at hi
    refine ⟨kind.symm,.str (by omega) len bytes (memory buf lo ?_)⟩
    simp only [List.length_cons,chars,List.length_map,String.length_toList]
    omega

abbrev position (row : Binding) (older : List Binding) (j : Nat) :=
  start row older + 56 + j * row.name.size

theorem Record.cell (rec : Record s row older) (lt : j < row.cells.size) :
    typeOf (row.cells[j]?.getD row.name.zero) = row.name.kind ∧
    Cell s (position row older j) (row.cells[j]?.getD row.name.zero) := by
  rw [Array.getElem?_eq_getElem lt,Option.getD_some]
  obtain ⟨lo,hi⟩ := region rec.fits
  have mul := Nat.mul_le_mul_right row.name.size (show j+1 ≤ row.cells.size from lt)
  rw [Nat.succ_mul,Nat.mul_comm row.cells.size] at mul
  apply payload (sym:=row.name) (i:=position row older j) (rec.fields.2.2.2.2.2.2.2.2.2 j lt) <;>
    unfold position <;> omega

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
