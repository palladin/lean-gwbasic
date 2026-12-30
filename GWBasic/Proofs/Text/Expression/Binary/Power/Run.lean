import GWBasic.Proofs.Text.Expression.Binary.Power.Return
import GWBasic.Proofs.Text.Expression.Calls.Recover

/-! Follow the real-power routine inside its 32-byte frame, until the stack is restored and it reaches a result or diagnostic. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.MBF (magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {p count bits : Nat} {base acc : Spec.Power.Binary} {rs : List XReg}
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}


def Run (n p need gas : Nat) (pc : Int64) (s : CPU.State) (m : MachineState) (ans : Evaluation Value) :=
  At n pc s m ∧ ∃ g dst t u, need ≤ g ∧ Frame s t regs ∧ At n dst t u ∧ Space u.data (p+32) ∧
    Calls.Preserved (p+32) m.data u.data ∧ Exit dst t ans ∧
    Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u)

theorem Run.before {g : Nat} (last : Run n p need g dst t u ans)
    (start : At n pc s m) (fr : Frame s t rs) (high : Calls.Preserved (p+32) m.data u.data)
    (eq : Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u))
    (sub : rs ⊆ regs := by decide) : Run n p need gas pc s m ans := by
  obtain ⟨_,j,ep,v,w,le,ft,out,sp,k,h,e⟩ := last
  exact ⟨start,_,_,_,_,le,(fr.weaken sub).trans ft,out,sp,high.trans k,h,eq.trans e⟩

theorem Run.finish (h : At n pc s m) (sp : Space m.data (p+32)) (path : Concludes cost pc s ans)
    (enough : need+cost ≤ gas) : Run n p need gas pc s m ans := by
  obtain ⟨ep,t,fr,q,exit⟩ := path
  obtain ⟨i,rfl⟩ := splitGas gas cost
  obtain ⟨g,u,le,h',kept,eq⟩ := h.walk q i
  exact ⟨h,_,_,_,_,by omega,fr,h',sp.keep kept,.upper kept,exit,eq⟩

theorem Run.release (h : At n pc s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (path : Concludes cost (pc+4) s ans) (enough : need+cost+1 ≤ gas)
    (op : ImageIndex.opcode pc = Calls.pop 32 := by rfl)
    (bound : index pc < ImageIndex.codeSize := by decide +kernel)
    (next : addressOK ImageIndex.codeSize (pc+4) := by decide +kernel) : Run n p need gas pc s m ans := by
  obtain ⟨i,rfl⟩ := splitGas gas 1
  obtain ⟨u,ht,sp',k,_,eq⟩ := Calls.adjust (cap := p+32) h sp (by have := sp.lower;omega) hi
    (by have := sp.aligned;omega) (by rw [op];exact Calls.add sp 32 pc) i bound next (by rw [op];exact nofun)
  exact (Run.finish ht sp' path (need := need) (gas := i) (by omega)).before h
    (Frame.refl (rs := regs)) k eq

end GWBasic.Proofs.Text.Expression.Binary.Power
