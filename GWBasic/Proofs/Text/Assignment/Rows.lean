import GWBasic.Proofs.Text.Assignment.Entry

/-! A record keeps its address, so earlier and later links still point at the right records. -/

namespace GWBasic.Proofs.Text.Assignment

open Core AArch64 Interactive Expression Expression.Symbols
open Spec (Datum Symbol Binding NumericType Value)
open Variables (Unique occupied entries entry contains chars view)
open Symbols.Heap (position start used region lengths)

variable {s t : CPU.State} {env : Runtime} {w shadow : Spec.Workspace}
  {row : Binding} {older newer rows : List Binding} {j pos lo hi : Nat}
  {sym : Symbol} {ix : List Nat} {v : Datum} {value : Value} {ty : NumericType}
  {letter : Fin 26} {bs : List UInt8}


theorem totals (xs ys : List Binding) :
    occupied (xs ++ ys) = occupied xs + occupied ys := by simp [occupied]

theorem cons (b : Binding) (xs : List Binding) :
    occupied (b::xs) = b.size + occupied xs := by simp [occupied]

theorem earlier (b : Binding) (fits : occupied (b::(newer ++ row::older)) ≤ 60300) :
    start b (newer ++ row::older) + b.size ≤ start row older := by
  rw [cons,totals,cons] at fits
  rw [startEq,startEq,totals,cons]
  omega

theorem sameLinks {b : Binding} (mem : entry (view t) b (newer ++ row::older)) :
    entry (view t) b (newer ++ replace row j v::older) := by
  have addr := addressEq (newer:=b::newer) (older:=older) (v:=v) (j:=j) (row:=row)
  rw [List.cons_append,List.cons_append] at addr
  unfold entry
  rw [addr,addressEq]
  exact mem

theorem amended (lt : j < row.cells.size) (fits : occupied (newer ++ row::older) ≤ 60300)
    (mem : entries (view s) (newer ++ row::older))
    (fr : Outside s t (position row older j) (position row older j + row.name.size))
    (cell : Variables.cell (view t) (position row older j) row.name v) :
    entries (view t) (newer ++ replace row j v :: older) := by
  induction newer with
  | nil =>
    rw [List.nil_append,entries] at mem ⊢
    rw [List.nil_append,cons] at fits
    have le := extent (older:=older) lt
    rw [startEq] at le
    exact ⟨written mem.1 fr cell,untouched mem.2 fr (by omega)⟩
  | cons b tail ih =>
    rw [List.cons_append,entries] at mem ⊢
    rw [List.cons_append] at fits
    have le := earlier b fits
    rw [cons] at fits
    exact ⟨sameLinks (fr.entry mem.1 (.inl (by unfold position;omega))),
      ih (by omega) mem.2⟩

end GWBasic.Proofs.Text.Assignment
