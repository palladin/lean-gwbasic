import GWBasic.Proofs.Text.Assignment.Region

/-! Update one cell and preserve its header and all siblings. -/

namespace GWBasic.Proofs.Text.Assignment

open Core AArch64 Interactive Expression Expression.Symbols
open Spec (Datum Symbol Binding NumericType Value)
open Variables (Unique occupied entries entry contains chars view)
open Symbols.Heap (position start used region lengths)

variable {s t : CPU.State} {env : Runtime} {w shadow : Spec.Workspace}
  {row : Binding} {older newer rows : List Binding} {j pos lo hi : Nat}
  {sym : Symbol} {ix : List Nat} {v : Datum} {value : Value} {ty : NumericType}
  {letter : Fin 26} {bs : List UInt8}


theorem written (mem : entry (view s) row older)
    (fr : Outside s t (position row older j) (position row older j + row.name.size))
    (cell : Variables.cell (view t) (position row older j) row.name v) :
    entry (view t) (replace row j v) older := by
  obtain ⟨small,len,chars',rank,dims,count,header,bounds,name,cells⟩ := mem
  have addr : start (replace row j v) older = start row older := addressEq (newer:=[])
  unfold entry
  dsimp only
  unfold Heap.start at addr
  rw [addr]
  refine ⟨small,len,chars',rank,dims,?_,fr.keep header ?_,fr.keep bounds ?_,fr.keep name ?_,?_⟩
  · simpa only [replace,Array.size_setIfInBounds] using count
  · left;change _ + 5 ≤ _;unfold position Heap.start;omega
  · left;change _ + 4 ≤ _;unfold position Heap.start;omega
  · left;rw [lengths];simp only [replace];unfold position Heap.start;omega
  · intro i valid
    have ok : i < row.cells.size := by simpa only [replace,Array.size_setIfInBounds] using valid
    simp only [replace,Array.getElem_setIfInBounds ok]
    split
    · subst i;exact cell
    · rename_i ne
      exact fr.cell (cells i ok) (separate (Ne.symm ne))

theorem startEq (row : Binding) (older : List Binding) :
    start row older = 61324 - (row.size + occupied older) := by
  simp [Heap.start,Variables.address,occupied]

theorem untouched (mem : entries (view s) older)
    (fr : Outside s t lo hi) (bound : hi + occupied older ≤ 61324) :
    entries (view t) older := by
  induction older with
  | nil => trivial
  | cons b tail ih =>
    rw [entries] at mem ⊢
    have occ : occupied (b::tail) = b.size + occupied tail := by simp [occupied]
    rw [occ] at bound
    exact ⟨fr.entry mem.1 (.inr (by rw [startEq];omega)),ih mem.2 (by omega)⟩

end GWBasic.Proofs.Text.Assignment
