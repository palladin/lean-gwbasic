import GWBasic.Proofs.Text.Evaluation.Target
import GWBasic.Proofs.Text.Expression.Symbols.Resolve

/-! A target is either a fixed numeric slot or a cell in a named record. -/

namespace GWBasic.Proofs.Text.Assignment

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {pc dst : Int64}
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

end GWBasic.Proofs.Text.Assignment
