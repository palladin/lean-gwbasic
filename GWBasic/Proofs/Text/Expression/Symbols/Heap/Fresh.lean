import GWBasic.Proofs.Text.Expression.Symbols.Heap.Existing

/-! The scalar and DIM allocation formulae agree with the physical cell count and the workspace capacity test. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry.Flow (size)
open Spec (Symbol)
open Spec.Session (perform)

variable {w : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line} {a : Nat}
  {b : UInt8} {pending : Spec.Pending} {k : Success} {sym : Symbol} {ix : List Nat}

namespace Heap

open Spec (Binding)
open Variables (occupied)
open Spec.Action (allocate)

variable {dims : List Nat}

def fresh (sym : Symbol) (ix : List Nat) : Binding :=
  let dims := ix.map (·+1)
  ⟨sym,dims,Array.replicate dims.prod sym.zero⟩

def insert (env : Runtime) (sym : Symbol) (ix : List Nat) :=
  {env with bindings := fresh sym ix :: env.bindings}

def floor (w : Spec.Workspace) := 1024 + Spec.textUsed w.lines
def ceiling (env : Runtime) := 61324 - occupied env.bindings
def space (w : Spec.Workspace) (env : Runtime) (sym : Symbol) (ix : List Nat) : Prop :=
  Spec.textUsed w.lines + occupied env.bindings + (fresh sym ix).size ≤ 60300

instance : Decidable (space w env sym ix) := Nat.decLe ..

theorem fits (ok : space w env sym ix) :
    Spec.textUsed w.lines + occupied (insert env sym ix).bindings ≤ 60300 := by
  unfold space at ok
  simp only [insert,occupied,List.map_cons,List.sum_cons] at ok ⊢
  omega

theorem below (ok : space w env sym ix) :
    floor w ≤ start (fresh sym ix) env.bindings ∧
    start (fresh sym ix) env.bindings + (fresh sym ix).size = ceiling env := by
  unfold space at ok
  have count : occupied (fresh sym ix::env.bindings) = (fresh sym ix).size + occupied env.bindings := by
    simp [occupied]
  simp only [floor,start,Variables.address,List.isEmpty_cons,Bool.false_eq_true,ite_false,ceiling,count]
  omega

theorem size (h : Indices ix) :
    (fresh sym ix).size = 56 + sym.size * ((sub ix 0 + 1) * (sub ix 1 + 1)) := by
  rcases shortList h.1 with rfl|⟨a,rfl⟩|⟨a,b,rfl⟩ <;> simp [Binding.size,fresh,sub]

theorem widthBound (sym : Symbol) : 1 ≤ sym.size ∧ sym.size ≤ 256 := by
  rw [Symbol.size]
  cases sym.kind with
  | none => decide
  | some k => cases k <;> decide

theorem amount (sym : Symbol) (h : Indices ix) :
    56 < (fresh sym ix).size ∧ (fresh sym ix).size < 2^64 := by
  have first := sub_bound h 0
  have second := sub_bound h 1
  obtain ⟨lo,hi⟩ := widthBound sym
  have up := Nat.mul_le_mul hi (Nat.mul_le_mul (Nat.succ_le_succ first) (Nat.succ_le_succ second))
  have pos := Nat.mul_pos lo (Nat.mul_pos (Nat.succ_pos (sub ix 0)) (Nat.succ_pos (sub ix 1)))
  rw [size h]
  constructor
  · exact Nat.lt_add_of_pos_right pos
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_left up 56) (by decide)

theorem allocate_eq (action : Action.Done Binding)
    (missing : env.lookup sym (!ix.isEmpty) = none) :
    perform .terminal (env.state w pending) loc env (allocate w sym ix) action =
    if space w env sym ix then action (insert env sym ix) (env.state w pending) (fresh sym ix)
    else Spec.Session.sendError .terminal (env.state w pending) loc env (.basic .memory) := by
  have room : space w env sym ix ↔ Spec.textUsed w.lines + (env.bindings.map Binding.size).sum +
      56 + sym.size * (ix.map (·+1)).prod ≤ Core.programCapacity.toNat := by
    simp [space,occupied,fresh,Binding.size,Core.programCapacity,Nat.add_assoc]
  rw [allocate,Action.bind,Action.environment]
  simp only [missing,Option.isSome_none,Bool.false_eq_true,ite_false]
  split
  · rename_i ok
    rw [decide_eq_true (room.mp ok)]
    rfl
  · rename_i full
    rw [decide_eq_false (mt room.mpr full)]
    rfl

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
