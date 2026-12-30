import GWBasic.Proofs.Text.Expression.Symbols.Heap.Cells

/-! Every older binding and cell lies above the new record, so inserting a name preserves them. -/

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

open Spec.Action (resolve allocate)
variable {done : Action.Done (Binding × Nat)}

open Interactive.Entry (Writes get_write byte_widen)


theorem preserve (h : Patch s t i j) (mem : contains (view s) p bs) (above : j ≤ p) :
    contains (view t) p bs := by
  intro k lt
  rw [←mem k lt,view,view]
  split
  · rename_i ok;exact h.read _ (by omega) (.inr (by omega))
  · rfl

theorem preserveCell (h : Patch s t i j) (mem : Variables.cell (view s) p sym v)
    (above : j ≤ p) : Variables.cell (view t) p sym v := by
  cases v with
  | num x => exact ⟨mem.1,preserve h mem.2 above⟩
  | str x => exact ⟨mem.1,mem.2.1,mem.2.2.1,preserve h mem.2.2.2 above⟩

theorem preserveEntry (h : Patch s t i j) (mem : entry (view s) row older)
    (above : j ≤ Variables.address (row::older)) : entry (view t) row older := by
  obtain ⟨lo,hi,ok,rank,extents,count,head,dims,name,cells⟩ := mem
  exact ⟨lo,hi,ok,rank,extents,count,preserve h head above,preserve h dims (by omega),
    preserve h name (by omega),fun k lt => preserveCell h (cells k lt) (by omega)⟩

theorem preserveEntries (h : Patch s t i j) (mem : entries (view s) rows)
    (above : j ≤ 61324 - occupied rows) : entries (view t) rows := by
  induction rows with
  | nil => trivial
  | cons row older ih =>
    rw [entries] at mem ⊢
    exact ⟨preserveEntry h mem.1 above,ih mem.2 (by rw [used] at above;omega)⟩

theorem installed (ok : space w env sym ix) (id : Label r last ptr sym) (lim : Indices ix)
    (h : Patch s t (start (fresh sym ix) env.bindings) (ceiling env))
    (built : Built t (start (fresh sym ix) env.bindings) sym ix env.bindings)
    (old : entries (view s) env.bindings) :
    entries (view t) (insert env sym ix).bindings := by
  have cap := fits ok
  have f : occupied (fresh sym ix::env.bindings) ≤ 60300 :=
    Nat.le_trans (Nat.le_add_left _ _) cap
  exact ⟨fields built id lim f,preserveEntries h old (Nat.le_refl _)⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
