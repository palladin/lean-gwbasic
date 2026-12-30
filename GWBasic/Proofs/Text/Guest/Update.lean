import GWBasic.Proofs.Text.Guest.Order

/-! The order of hardware slots is independent of the order of the association list. -/

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {gas n i j a k : Nat} {b : UInt8} {xs ys : Rows} {env : Runtime}

structure Change (d e : MachineData) (i a : Nat) (b : UInt8) : Prop where
  value : Cell e i a b
  kept : ∀ {j k v}, j < 512 → j ≠ i → Cell d j k v → Cell e j k v

theorem updated (h : Guest xs d) (perm : (put a b xs).Perm ys)
    (len : ys.length ≤ 512) (count : HasWord e 66032 ys.length) (buf : Cells e 0 ys) :
    Guest (put a b xs) e := by
  refine ⟨by rw [perm.length_eq];exact len,uniquePut h,by rw [perm.length_eq];exact count,
    ys,perm,?_⟩
  intro j hj
  have item := buf j hj
  rw [Nat.zero_add] at item
  refine ⟨item.1,item.2.1,?_⟩
  rw [BitVec.ofNat_add]
  exact item.2.2

theorem replaced {old : UInt8} (h : Guest xs d) (lt : i < xs.length)
    (slot : Cell d i a old) (change : Change d e i a b) (count : HasWord e 66032 xs.length) :
    Guest (put a b xs) e := by
  obtain ⟨ys,p,buf⟩ := cells h
  have li : i < ys.length := by rwa [←p.length_eq]
  have atI := buf i li
  rw [Nat.zero_add] at atI
  have equal := atI.keyEq slot
  have nodup := (p.map Prod.fst).nodup_iff.mp h.unique
  have order := (perm p).trans (replace (b:=b) nodup li equal)
  apply updated h order
  · rw [List.length_set,←p.length_eq];exact h.length
  · rw [List.length_set,←p.length_eq];exact count
  intro j hj
  rw [Nat.zero_add,List.getElem_set]
  rw [List.length_set] at hj
  by_cases same : i = j
  · subst j;rw [ite_eq_left rfl];exact change.value
  rw [ite_eq_right same]
  have cell := buf j hj
  rw [Nat.zero_add] at cell
  exact change.kept (by have := h.length;have := p.length_eq;omega) (Ne.symm same) cell

theorem appended (h : Guest xs d) (lt : xs.length < 512) (miss : xs.lookup a = none)
    (change : Change d e xs.length a b) (count : HasWord e 66032 (xs.length+1)) :
    Guest (put a b xs) e := by
  obtain ⟨ys,p,buf⟩ := cells h
  have order : (put a b xs).Perm (ys++[(a,b)]) := by
    rw [put,absent miss]
    exact (List.Perm.cons _ p).trans (List.perm_append_comm (l₁:=[(a,b)]) (l₂:=ys))
  apply updated h order
  · rw [List.length_append,←p.length_eq];exact lt
  · rw [List.length_append,←p.length_eq];exact count
  intro j hj
  rw [Nat.zero_add]
  by_cases prev : j < ys.length
  · rw [List.getElem_append_left prev]
    have cell := buf j prev
    rw [Nat.zero_add] at cell
    exact change.kept (by have := p.length_eq;omega) (by have := p.length_eq;omega) cell
  rw [List.length_append,List.length_singleton] at hj
  have final : j = ys.length := by omega
  subst j
  rw [List.getElem_append_right (Nat.le_refl _)]
  simpa [p.length_eq] using change.value

end GWBasic.Proofs.Text.Guest
