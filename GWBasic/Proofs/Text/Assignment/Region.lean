import GWBasic.Proofs.Text.Assignment.Bindings

/-! A store stays within the selected cell. The record header and disjoint cells survive. -/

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


def Outside (s t : CPU.State) (lo hi : Nat) : Prop :=
  ∀ k, k < 65536 → (k < lo ∨ hi ≤ k) → t.read (.ofNat 64 k) = s.read (.ofNat 64 k)

theorem Outside.keep (h : Outside s t lo hi) (buf : contains (view s) pos bs)
    (away : pos + bs.length ≤ lo ∨ hi ≤ pos) : contains (view t) pos bs := by
  intro k lt
  rw [←buf k lt,view,view]
  split
  · rename_i r;exact h _ (by omega) (by omega)
  · rfl

theorem Outside.cell (h : Outside s t lo hi) (cell : Variables.cell (view s) pos sym v)
    (away : pos + sym.size ≤ lo ∨ hi ≤ pos) : Variables.cell (view t) pos sym v := by
  cases v with
  | num x =>
    refine ⟨cell.1,h.keep cell.2 ?_⟩
    rw [Interactive.Entry.Packed.size,storageValue_kind]
    simp only [Symbol.size,cell.1] at away
    cases eq : x.kind <;> rw [eq] at away <;> exact away
  | str x =>
    obtain ⟨kind,len,chars',buf⟩ := cell
    refine ⟨kind,len,chars',h.keep buf ?_⟩
    simp only [List.length_cons,chars,List.length_map,String.length_toList]
    simp only [Symbol.size,kind] at away
    omega

theorem extent (lt : j < row.cells.size) :
    position row older j + row.name.size ≤ start row older + row.size := by
  have mul := Nat.mul_le_mul_right row.name.size (show j+1 ≤ row.cells.size from lt)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm row.cells.size] at mul
  unfold position Binding.size
  omega

theorem separate (ne : i ≠ j) :
    position row older i + row.name.size ≤ position row older j ∨
    position row older j + row.name.size ≤ position row older i := by
  unfold position
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have mul := Nat.mul_le_mul_right row.name.size (show i+1 ≤ j from lt)
    rw [Nat.add_mul,Nat.one_mul] at mul
    omega
  · have mul := Nat.mul_le_mul_right row.name.size (show j+1 ≤ i from lt)
    rw [Nat.add_mul,Nat.one_mul] at mul
    omega

theorem Outside.entry (h : Outside s t lo hi) (mem : Variables.entry (view s) row older)
    (away : start row older + row.size ≤ lo ∨ hi ≤ start row older) :
    Variables.entry (view t) row older := by
  obtain ⟨small,len,chars',rank,dims,count,header,bounds,name,cells⟩ := mem
  have min : 56 ≤ row.size := Nat.le_add_right _ _
  unfold Heap.start at away
  refine ⟨small,len,chars',rank,dims,count,h.keep header ?_,h.keep bounds ?_,h.keep name ?_,?_⟩
  · change _ + 5 ≤ lo ∨ _;omega
  · change _ + 4 ≤ lo ∨ _;omega
  · rw [lengths];omega
  · intro j lt
    apply h.cell (cells j lt)
    have bound := extent (older:=older) lt
    unfold position Heap.start at bound
    omega

end GWBasic.Proofs.Text.Assignment
