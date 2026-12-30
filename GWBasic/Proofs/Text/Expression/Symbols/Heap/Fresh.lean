import GWBasic.Proofs.Text.Expression.Symbols.Heap.Existing

/-! The scalar and DIM allocation formulae agree with the physical cell count and the workspace capacity test. -/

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
