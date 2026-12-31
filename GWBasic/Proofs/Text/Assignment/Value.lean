import GWBasic.Proofs.Text.Assignment.Region
import GWBasic.Proofs.Text.Expression.Symbols.Heap.Isolation
import GWBasic.Proofs.Interactive.Assignment.Memory

namespace GWBasic.Proofs.Text.Assignment

open Core AArch64 Interactive Expression Expression.Symbols
open Spec (Datum Symbol Binding NumericType Value)
open Variables (occupied entries entry contains chars view)
open Symbols.Heap (position start lengths)

variable {s t : CPU.State} {env : Runtime} {w shadow : Spec.Workspace} {row : Binding}
  {older newer : List Binding} {j pos lo hi : Nat} {sym : Symbol} {ix : List Nat} {v : Datum}
  {value : Value} {ty : NumericType}

/-! Update one cell and preserve its header and all siblings. -/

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

/-! A record keeps its address, so earlier and later links still point at the right records. -/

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

/-! Connect the value written by the processor with the BASIC slot type and capacity. -/

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
open Kraken.AArch64 (MachineState)

variable {m : MachineState} {i : Nat} {x : String}

def payload : Datum → List UInt8
  | .num x => valueBytes (storageValue x)
  | .str text => text.length.toUInt8 :: chars text

inductive Typed (sym : Symbol) : Datum → Prop
  | number {input value : Value} {ty} (kind : sym.kind = some ty)
      (converted : outcome (input.coerceTo ty) = some value) : Typed sym (.num value)
  | text {x : String} (kind : sym.kind = none) (len : x.length ≤ 255)
      (bytes : ∀ c ∈ x.toList, c.toNat ≤ 255) : Typed sym (.str x)

theorem Typed.length (h : Typed sym v) : (payload v).length ≤ sym.size := by
  cases h with
  | @number input value ty kind converted =>
    rw [payload,Entry.Packed.size,storageValue_kind,coerced_kind converted,Symbol.size,kind]
    cases ty <;> exact Nat.le_refl _
  | text kind len _ =>
    simp only [payload,List.length_cons,chars,List.length_map,String.length_toList,Symbol.size,kind]
    omega

theorem Typed.cell (h : Typed sym v) (write : Writes s t pos (payload v) regs)
    (low : 1024 ≤ pos) (high : pos+sym.size ≤ 61324) :
    Variables.cell (view t) pos sym v := by
  have bound := h.length
  have bytes := write.bytes (by omega)
  have keep : contains (view t) pos (payload v) := by
    intro i lt
    rw [view,ite_eq_left (by omega)]
    exact bytes i lt
  cases h with
  | number kind converted => exact ⟨kind.trans (congrArg some (coerced_kind converted).symm),keep⟩
  | text kind len ok => exact ⟨kind,len,ok,keep⟩

theorem Typed.outside (h : Typed sym v) (write : Writes s t pos (payload v) regs)
    (high : pos+sym.size ≤ 61324) : Outside s t pos (pos+sym.size) := by
  intro i lt away
  have := h.length
  have b : bytesAt s i [s.read (.ofNat 64 i)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
  exact (bytesAt.cons.mp (write.preserve (by omega) b (by simp;omega) (by simp;omega))).1

theorem namedRange (chosen : Symbols.Selected env sym ix row j pos)
    (fit : Spec.textUsed w.lines + occupied env.bindings ≤ 60300) :
    Heap.floor w ≤ pos ∧ pos + sym.size ≤ 61324 := by
  obtain ⟨older,⟨newer,eq⟩,ptr⟩ := chosen.address
  rw [←eq,totals,cons] at fit
  have bound := extent (older:=older) chosen.valid
  rw [←chosen.name,ptr]
  unfold Heap.floor
  change _ ≤ position row older j ∧ position row older j + row.name.size ≤ _
  rw [startEq] at bound
  unfold position at bound ⊢
  rw [startEq] at bound ⊢
  omega

theorem Place.bound (place : Place env sym ix pos) (saved : Saved w env shadow s m) :
    512 ≤ pos ∧ pos + sym.size ≤ 61324 ∧
      (pos + sym.size ≤ 876 ∨ Heap.floor w ≤ pos) := by
  cases place with
  | bank i k a kind =>
    rw [Symbol.size,kind]
    cases k <;> simp only [slot] <;> omega
  | named _ chosen =>
    obtain ⟨lo,hi⟩ := namedRange chosen saved.fits
    exact ⟨by unfold Heap.floor at lo;omega,hi,.inr lo⟩

end GWBasic.Proofs.Text.Assignment
