import GWBasic.Proofs.Text.Expression.Symbols.Location
import GWBasic.Proofs.Text.Expression.Symbols.Cell

/-! Read a binding in the downward-growing workspace, including its link and typed payload. -/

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


abbrev start (row : Binding) (older : List Binding) := Variables.address (row::older)

theorem used (row : Binding) (older : List Binding) :
    occupied (row::older) = 56 + row.name.size * row.cells.size + occupied older := by
  simp [occupied,Binding.size]

theorem region (fits : occupied (row::older) ≤ 60300) :
    1024 ≤ start row older ∧ start row older + 56 + row.name.size * row.cells.size ≤ 61324 := by
  rw [used] at fits
  simp only [start,Variables.address,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,used]
  omega

theorem lengths (sym : Symbol) : (chars sym.name).length = sym.name.length := by
  simp [chars, String.length_toList]

theorem smaller (rows : List Binding) : Variables.address rows < 65536 := by
  unfold Variables.address
  split <;> omega

theorem memory (h : contains (view s) p bs) (lo : 1024 ≤ p) (hi : p + bs.length ≤ 61440) :
    bytesAt s p bs := by
  intro i lt
  simpa only [view,ite_eq_left (show 1024 ≤ p+i ∧ p+i < 61440 by omega)] using h i lt

def codeOf (sym : Symbol) : UInt8 := if sym.kind.isNone then 1 else sym.size.toUInt8

theorem widenCode (sym : Symbol) : CPU.widen (codeOf sym) = tag sym.kind := by
  rcases sym with ⟨_,_|_|_|_⟩ <;> rfl

theorem code_eq (a b : Symbol) : tag a.kind = tag b.kind ↔ a.kind = b.kind := by
  cases a.kind with
  | none => cases b.kind with
    | none => simp
    | some k => cases k <;> decide
  | some k =>
    cases b.kind with
    | none => cases k <;> decide
    | some j => cases k <;> cases j <;> decide

structure Record (s : CPU.State) (row : Binding) (older : List Binding) : Prop where
  fits : occupied (row::older) ≤ 60300
  fields : entry (view s) row older

theorem Record.header (rec : Record s row older) :
    bytesAt s (start row older) (littleEndian (Variables.address older) 2 ++
      [codeOf row.name,row.dimensions.length.toUInt8,row.name.name.length.toUInt8]) := by
  obtain ⟨lo,hi⟩ := region rec.fits
  apply memory rec.fields.2.2.2.2.2.2.1 lo
  change start row older + 5 ≤ 61440
  omega

theorem Record.name (rec : Record s row older) :
    bytesAt s (start row older + 10) (chars row.name.name) := by
  obtain ⟨lo,hi⟩ := region rec.fits
  have len := rec.fields.2.1
  apply memory (p:=start row older + 10) rec.fields.2.2.2.2.2.2.2.2.1 (by omega)
  rw [lengths]
  omega

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
