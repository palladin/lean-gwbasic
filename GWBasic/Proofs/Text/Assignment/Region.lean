import GWBasic.Proofs.Text.Evaluation.Target
import GWBasic.Proofs.Text.Expression.Symbols.Resolve
import GWBasic.Proofs.Text.Expression.Symbols.Heap.Payload

namespace GWBasic.Proofs.Text.Assignment

open Expression
open Core AArch64 Interactive

/-! A target is either a fixed numeric slot or a cell in a named record. -/

section
open Evaluation
open Spec (Symbol Binding NumericType)
open Expression.Symbols

variable {env : Spec.Environment} {a : Nat} {c : Char} {k : Success} {b : UInt8} {sym : Symbol}
  {ix : List Nat} {i : Nat} {other : Spec.Environment} {row : Binding} {j pos : Nat}
  {ty : NumericType} {letter : Fin 26}

theorem preserve (h : Symbols.Selected env sym ix row j pos) (more : Growth env other) :
    Symbols.Selected other sym ix row j pos := by
  induction more with
  | start => exact h
  | @add e b _ fresh ih =>
    obtain ⟨suffix,part,ptr⟩ := ih.address
    refine ⟨ih.name,?_,ih.index,ih.valid,suffix,?_,ptr⟩
    · have ne : ¬ (b.name == sym && (!b.dimensions.isEmpty) == (!ix.isEmpty)) = true := by
        intro same
        obtain ⟨name,array⟩ := Bool.and_eq_true _ _ |>.mp same
        rw [beq_iff_eq.mp name,beq_iff_eq.mp array,ih.found] at fresh
        contradiction
      rw [Spec.Environment.lookup]
      simp only [List.find?_cons,Bool.eq_false_iff.mpr ne]
      exact ih.found
    · obtain ⟨pre,eq⟩ := part
      exact ⟨b::pre,congrArg (b :: ·) eq⟩

inductive Place (env : Spec.Environment) (sym : Symbol) (ix : List Nat) : Nat → Prop
  | bank (letter : Fin 26) (ty : NumericType) (scalar : sym.scalar ix = some ⟨initial letter,ty⟩)
      (kind : sym.kind = some ty) : Place env sym ix (Interactive.slot letter ty)
  | named {row : Binding} {j pos : Nat} (array : sym.scalar ix = none)
      (cell : Symbols.Selected env sym ix row j pos) : Place env sym ix pos

theorem Place.grow (h : Place env sym ix pos) (more : Growth env other) : Place other sym ix pos := by
  cases h with
  | bank i k a b => exact .bank i k a b
  | named a cell => exact .named a (preserve cell more)

theorem scalarKind (h : sym.scalar ix = some ⟨initial letter,ty⟩) : sym.kind = some ty := by
  unfold Symbol.scalar at h
  cases ix <;> simp only [List.isEmpty_cons,List.isEmpty_nil,guard,ite_true,Bool.false_eq_true,ite_false] at h
  case cons => contradiction
  cases l : sym.name.toList with
  | nil => rw [l] at h;contradiction
  | cons c cs =>
    rw [l] at h
    cases cs with
    | cons => contradiction
    | nil =>
      cases eq : sym.kind with
      | none => rw [eq] at h;contradiction
      | some x =>
        rw [eq] at h
        change some (⟨c,x⟩ : Spec.Variable) = some _ at h
        cases h
        rfl

end

/-! Only the chosen binding changes when storing a named value. -/

section
open Spec (Datum Binding)
open Interactive.Entry.Flow (size)
open Evaluation
open Expression.Symbols
open Variables (Unique occupied)

variable {env : Runtime} {v : Datum} {b : UInt8} {row : Binding} {older newer rows : List Binding}
  {j : Nat}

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

end

/-! A store stays within the selected cell. The record header and disjoint cells survive. -/

open Statement (Fragment)
open Spec (Datum Symbol Binding)
open Interactive.Entry.Flow (size)
open Control.Reference (keep)
open Evaluation
open Expression.Symbols
open Variables (entry contains chars view)
open Symbols.Heap (position start lengths)

variable {s t : CPU.State} {r : Fragment} {v : Datum} {k : Success} {sym : Symbol} {i : Nat}
  {row : Binding} {older : List Binding} {j pos : Nat} {lo hi : Nat} {bs : List UInt8}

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
