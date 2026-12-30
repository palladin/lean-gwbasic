import GWBasic.Proofs.Text.Assignment.Value

/-! One-letter numeric scalars use the three fixed banks below the program. -/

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


def bank (w : Spec.Workspace) (i : Fin 26) (ty : NumericType) (v : Value) :=
  {w with vars := w.vars.write (name i ty) v}

theorem scalar {input : Value} (h : Stored shadow s)
    (converted : outcome (input.coerceTo ty) = some value)
    (write : Writes s t (slot letter ty) (payload (.num value)) regs) :
    Stored (bank shadow letter ty value) t := by
  refine Entry.Flow.Assignment.update h ?_ converted write
  rw [Spec.assign,show (name letter ty).kind = ty from rfl]
  generalize input.coerceTo ty = result at converted ⊢
  induction result with
  | ok x => cases converted;rfl
  | error => contradiction
  | overflow _ ih | divisionByZero _ ih => exact ih converted

theorem fixed (saved : Saved w env shadow s m) (kind : sym.kind = some ty)
    (typed : Typed sym (.num value))
    (write : Writes s t (slot letter ty) (payload (.num value)) regs)
    (high : CPU.PreservesUpper m.data u.data) :
    Saved (bank w letter ty value) env (bank shadow letter ty value) t u ∧
      (Stored shadow s → Stored (bank shadow letter ty value) t) := by
  have valid := saved.table.valid
  have fit : slot letter ty + sym.size ≤ 876 := by
    rw [Symbol.size,kind];cases ty <;> simp only [slot] <;> omega
  have outside := typed.outside write (by omega)
  constructor
  · exact ⟨⟨⟨valid.toListing,valid.size,valid.order,valid.current,valid.plain⟩,
      saved.table.current,saved.table.rows⟩,congrArg (fun vars => vars.write (name letter ty) value) saved.cells,
      saved.fits,saved.persistent.keep (.upper high) (by
        unfold Zero.Mapped
        rw [high.memory _ _ (by decide) (by decide)]
        exact saved.persistent.scratch),
      saved.variables.keep (fun i a b => outside _ (by omega) (.inr (by omega)))
        (high.memory _ _ (by decide) (by decide)) (high.memory _ _ (by decide) (by decide))⟩
  intro mem
  cases typed with
  | number k converted =>
    cases Option.some.inj (kind.symm.trans k)
    exact scalar mem converted write

end GWBasic.Proofs.Text.Assignment
