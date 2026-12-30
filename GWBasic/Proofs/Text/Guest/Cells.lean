import GWBasic.Proofs.Text.Expression.Steps
import GWBasic.Proofs.Text.Expression.Calls.Access

/-! Guest memory uses eight-byte entries with a 20-bit key in the first word and a byte at offset four. -/

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)
open ImageIndex (opcode)

abbrev Rows := List (Nat × UInt8)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {gas n i j a k : Nat} {b : UInt8} {xs ys : Rows} {env : Runtime}

def ptr (i : Nat) : Word := .ofNat 64 (139264 + 8*i)

def Cell (d : MachineData) (i a : Nat) (b : UInt8) : Prop :=
  a < 1048576 ∧ Mem.loadBytes d.dmem (ptr i) 4 = some ((BitVec.ofNat 32 a).toBytes 4) ∧
  Mem.loadBytes d.dmem (ptr i + 4) 1 = some [b]

def Cells (d : MachineData) (i : Nat) (xs : Rows) : Prop :=
  ∀ j (h : j < xs.length), Cell d (i+j) xs[j].1 xs[j].2

theorem Cells.head (h : Cells d i ((k,b)::xs)) : Cell d i k b := h 0 (by simp)

theorem Cells.tail (h : Cells d i ((k,b)::xs)) : Cells d (i+1) xs := by
  intro j hj
  rw [show i+1+j = i+(j+1) by omega]
  exact h (j+1) (by simpa)

theorem Cell.keep (h : Cell d i k b) (hi : i < 512) (fr : CPU.PreservesUpper d e) :
    Cell e i k b := by
  have bound : (ptr i).toNat = 139264 + 8*i := by rw [ptr,BitVec.toNat_ofNat];omega
  have value : (ptr i + 4).toNat = 139264 + 8*i + 4 := by
    rw [BitVec.toNat_add,bound,show (4 : Word).toNat = 4 from rfl];omega
  exact ⟨h.1,(fr.memory _ _ (by omega) (by omega)).trans h.2.1,(fr.memory _ _ (by omega) (by omega)).trans h.2.2⟩

theorem Cells.keep (h : Cells d i xs) (hi : i+xs.length ≤ 512) (fr : CPU.PreservesUpper d e) :
    Cells e i xs := fun j hj => (h j hj).keep (by omega) fr

theorem member (unique : (xs.map Prod.fst).Nodup) (mem : (a,b) ∈ xs) :
    xs.lookup a = some b := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq;simp
    have ne : a ≠ k := by
      intro eq
      apply unique.1
      exact List.mem_map.mpr ⟨(a,b),tail,eq⟩
    simpa [List.lookup,beq_eq_false_iff_ne.mpr ne] using ih unique.2 tail

theorem permutation (unique : (xs.map Prod.fst).Nodup) (perm : xs.Perm ys) :
    xs.lookup a = ys.lookup a := by
  cases eq : ys.lookup a with
  | none =>
    rw [List.lookup_eq_none_iff] at eq ⊢
    exact fun p m => eq p (perm.mem_iff.mp m)
  | some v =>
    obtain ⟨l,r,rfl,_⟩ := List.lookup_eq_some_iff.mp eq
    exact member unique (perm.mem_iff.mpr (by simp))

theorem cells (h : Guest xs d) : ∃ ys, xs.Perm ys ∧ Cells d 0 ys := by
  obtain ⟨ys,perm,hs⟩ := h.slots
  refine ⟨ys,perm,?_⟩
  intro j hj
  rw [Nat.zero_add]
  obtain ⟨lt,word,byte⟩ := hs j hj
  refine ⟨lt,word,?_⟩
  rw [BitVec.ofNat_add] at byte
  exact byte

end GWBasic.Proofs.Text.Guest
