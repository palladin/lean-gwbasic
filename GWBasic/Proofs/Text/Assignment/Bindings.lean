import GWBasic.Proofs.Text.Assignment.Place
import GWBasic.Proofs.Text.Expression.Symbols.Heap.Payload

/-! Only the chosen binding changes when storing a named value. -/

namespace GWBasic.Proofs.Text.Assignment

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Evaluation
open Spec (Symbol Binding)
open Spec.Action (allocate)
variable {sym : Symbol} {ix steps : List Nat} {tail : Code} {i : Nat}

open Expression.Symbols
open Spec (NumericType Value)
variable {other : Spec.Environment} {row : Binding} {older newer rows : List Binding}
  {j pos : Nat} {ty : NumericType} {letter : Fin 26} {value : Value}

open Variables (Unique occupied entries entry contains chars view)
open Symbols.Heap (position start used region lengths)
variable {old : Binding} {lo hi : Nat} {bs : List UInt8}


def replace (row : Binding) (j : Nat) (v : Datum) :=
  {row with cells := row.cells.setIfInBounds j v}

def edit (row : Binding) (j : Nat) (v : Datum) (item : Binding) :=
  if item.name == row.name && item.dimensions == row.dimensions then replace row j v else item

def update (env : Runtime) (row : Binding) (j : Nat) (v : Datum) :=
  {env with bindings := env.bindings.map (edit row j v)}

theorem sizeEq : (replace row j v).size = row.size := by
  simp [Binding.size,replace]

theorem editOther (miss : Variables.key row ∉ rows.map Variables.key) :
    rows.map (edit row j v) = rows := by
  refine Eq.trans (b:=rows.map id) ?_ (List.map_id _)
  apply List.map_congr_left
  intro b mem
  rw [edit]
  split
  · rename_i h
    obtain ⟨eq,ds⟩ := Bool.and_eq_true _ _ |>.mp h
    exact False.elim (miss (List.mem_map.mpr ⟨b,mem,by simp [Variables.key,
      beq_iff_eq.mp eq,beq_iff_eq.mp ds]⟩))
  · rfl

theorem editRows (unique : Unique (newer ++ row::older)) :
    (newer ++ row::older).map (edit row j v) = newer ++ replace row j v :: older := by
  have nodup := (List.perm_middle.map Variables.key).nodup_iff.mp unique
  rw [List.map_cons,List.nodup_cons,List.map_append,List.mem_append] at nodup
  have miss := not_or.mp nodup.1
  rw [List.map_append,List.map_cons,editOther miss.1,editOther miss.2]
  simp [edit]

theorem occupiedEq :
    occupied (newer ++ replace row j v :: older) = occupied (newer ++ row::older) := by
  simp [occupied,sizeEq]

theorem addressEq :
    Variables.address (newer ++ replace row j v :: older) = Variables.address (newer ++ row::older) := by
  simp [Variables.address,occupiedEq]

theorem uniqueEq (unique : Unique (newer ++ row::older)) :
    Unique (newer ++ replace row j v :: older) := by
  simpa [Unique,Variables.key,replace] using unique

end GWBasic.Proofs.Text.Assignment
