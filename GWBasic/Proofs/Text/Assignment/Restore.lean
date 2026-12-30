import GWBasic.Proofs.Text.Assignment.Store
import GWBasic.Proofs.Text.Evaluation.Atom

/-! Reload the saved address and type after arbitrary right-hand-side effects and any newly allocated names. -/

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

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
variable {x : String} {done : Action.Done Spec.Workspace}

open Calls (frame Space Slot SavedSlots)
open ImageIndex (opcode)
variable {prior : Spec.Environment} {before : CPU.State} {prev : MachineData}


def slots (pos : Nat) (sym : Symbol) : List (Nat × Word) :=
  [(262128,.ofNat 64 pos),(262136,tag sym.kind)]

abbrev savedTarget (pos : Nat) (sym : Symbol) (env : Spec.Environment) (s : CPU.State) (d : MachineData) :=
  frame (outer env s d) 262128 (slots pos sym) 0

theorem restore (h : Top w env shadow r loc lines last textpc%L.storeNamed_32
    (savedTarget pos sym prior before prev) n xs textpc%L.storeNamed_32 s m)
    (place : Place prior sym ix pos) (val : ValueAt 0 n s m.data v) (gas : Nat) :
    ∃ t u, Focus w env shadow r loc lines last n xs textpc%L.storeNamed_40 t u ∧
      Place env sym ix pos ∧ Expression.Returned t u.data v ∧
      t.get .X2 = .ofNat 64 pos ∧ t.get .X8 = tag sym.kind ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have sp : Space m.data 262128 := Space.live h
  have addr := (Calls.saved h 262128 (.ofNat 64 pos) (by simp [slots])).2.2
  have ty := (Calls.saved h 262136 (tag sym.kind) (by simp [slots])).2.2
  obtain ⟨a,ha,ka,ea⟩ := Calls.two h.machine sp .X2 .X8 0 addr ty (gas+1)
  have op : opcode (textpc%L.storeNamed_32 + 4) = Calls.pop 16 := rfl
  obtain ⟨u,last,space,ku,_,eu⟩ := Calls.adjust (cap:=262144) (q:=262144) ha (sp.keep ka)
    (by decide) (by decide) (by decide) (by rw [op];exact Calls.add (sp.keep ka) 16 _) gas
  let t := (s.put .X2 (.ofNat 64 pos)).put .X8 (tag sym.kind)
  have fr : Frame s t [.X2,.X8] := (Frame.refl.put (by decide)).put (by decide)
  have k : Calls.Preserved 262144 m.data u.data := (Calls.Preserved.upper ka).trans ku
  have growth : Growth prior env := (h.saved.history prior prev rfl).1
  exact ⟨t,u,⟨h.ok,h.input,h.source.keep fr,k.active h.active fr last space,keep h.cursor fr,last.area.count,
    h.capacity⟩,place.grow growth,(k.valueAt val fr).result,by simp [t,get_put],by simp [t,get_put],ea.trans eu⟩

end GWBasic.Proofs.Text.Assignment
