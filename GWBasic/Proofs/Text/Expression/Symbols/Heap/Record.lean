import GWBasic.Proofs.Text.Expression.Symbols.Location
import GWBasic.Proofs.Text.Expression.Symbols.Cell

/-! Read a binding in the downward-growing workspace, including its link and typed payload. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry.Flow (size)
open Spec (Symbol)

variable {s : CPU.State} {a i j p : Nat} {b : UInt8} {k : Success} {sym : Symbol} {bs : List UInt8}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entry chars view)

variable {row : Binding} {older rows : List Binding}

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
