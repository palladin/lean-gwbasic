import GWBasic.Proofs.Text.Assignment.Value

/-! Store a named value without changing the table size, its root, or any device state. -/

namespace GWBasic.Proofs.Text.Assignment

open Core AArch64 Interactive Expression Expression.Symbols
open Spec (Datum Symbol Binding NumericType Value)
open Variables (Unique occupied entries entry contains chars view)
open Symbols.Heap (position start used region lengths)

variable {s t : CPU.State} {env : Runtime} {w shadow : Spec.Workspace}
  {row : Binding} {older newer rows : List Binding} {j pos lo hi : Nat}
  {sym : Symbol} {ix : List Nat} {v : Datum} {value : Value} {ty : NumericType}
  {letter : Fin 26} {bs : List UInt8}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
open Kraken.AArch64 (MachineData MachineState)

variable {m u : MachineState} {d e : MachineData} {n i : Nat} {x : String}


theorem named (chosen : Symbols.Selected env sym ix row j pos)
    (saved : Saved w env shadow s m) (typed : Typed sym v)
    (write : Writes s t pos (payload v) regs) (after : Temps.At n pc t u)
    (high : CPU.PreservesUpper m.data u.data) :
    Saved w (update env row j v) shadow t u := by
  obtain ⟨lo,hi⟩ := namedRange chosen saved.fits
  have min : 1024 ≤ pos := by unfold Heap.floor at lo;omega
  have mem := saved.variables
  have old := saved.persistent.keep (.upper high) ⟨_,after.area.count⟩
  have root := mem.head
  have rows := mem.bindings
  have uniq := mem.unique
  have fit := saved.fits
  have outside := typed.outside write hi
  have changed := typed.cell write min hi
  obtain ⟨older,⟨newer,eq⟩,ptr⟩ := chosen.address
  rw [←eq] at rows uniq fit root
  have same : (update env row j v).bindings = newer ++ replace row j v::older := by
    rw [update,←eq,editRows uniq]
  refine ⟨saved.table,saved.cells,by rw [same,occupiedEq];exact fit,
    ⟨old.scratch,old.mapped,old.guest,old.width,old.bar⟩,?_,?_,?_,?_,mem.segmentBound,?_⟩
  · rw [same,addressEq]
    exact (high.memory _ _ (by decide) (by decide)).trans root
  · exact (high.memory _ _ (by decide) (by decide)).trans mem.segment
  · intro l
    exact (outside _ (by omega) (.inl (by omega))).trans (mem.types l)
  · rw [same]
    rw [←chosen.name,ptr] at outside changed
    exact amended chosen.valid (by omega) rows outside changed
  · rw [same]
    exact uniqueEq uniq

theorem stored (h : Stored shadow s) (lo : Heap.floor w ≤ pos) (table : Table w shadow)
    (typed : Typed sym v) (write : Writes s t pos (payload v) regs)
    (hi : pos+sym.size ≤ 61324) : Stored shadow t := by
  have bound := typed.length
  have fit : pos + (payload v).length ≤ 65536 := by omega
  rw [Heap.floor,table.used] at lo
  refine ⟨h.capacity,(write.reg _ (by decide)).trans h.current,?_,?_,
    write.preserve fit h.idle (by decide) (.inl (by simp;omega)),h.typed,?_⟩
  · rw [write.reg _ (by decide)];exact h.limit
  · have := h.capacity
    exact write.preserve fit h.listing (by rw [program_size];omega) (.inl (by rw [program_size];omega))
  intro l k
  have size : (valueBytes (Interactive.scalar shadow l k)).length ≤ 8 := by
    cases Interactive.scalar shadow l k <;> simp [valueBytes,littleEndian]
  apply write.preserve fit (h.values l k)
  · cases k <;> simp only [slot] at * <;> omega
  · left;cases k <;> simp only [slot] at * <;> omega

end GWBasic.Proofs.Text.Assignment
