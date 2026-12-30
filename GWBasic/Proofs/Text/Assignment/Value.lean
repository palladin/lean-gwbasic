import GWBasic.Proofs.Text.Assignment.Rows
import GWBasic.Proofs.Text.Expression.Symbols.Heap.Isolation
import GWBasic.Proofs.Interactive.Assignment.Memory

/-! Connect the value written by the processor with the BASIC slot type and capacity. -/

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
