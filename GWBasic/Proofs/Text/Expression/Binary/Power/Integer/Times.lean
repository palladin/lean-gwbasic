import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Sites

/-! A rounded product either returns to the loop or exits through the first overflow, without a subsequent multiply or reciprocal. -/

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
open Spec.MBF (Magnitude)
variable {v : Magnitude}
open Interactive.Entry.Scan.Extended.Conversion (Site)
open Interactive.Entry.Scan.Extended.Conversion renaming callRegs → convScratch
open Interactive.Entry.Arithmetic (Other)

namespace Integer

open Spec.MBF.Product (guardBits normalize multiply)
open Entry.Arithmetic.Multiply (guardNormal)
open Entry (compared_lt get_tested tested_eq)

variable {ep : Int64} {z : Value} {pair : Value × Bool} {num e : Nat} {power : Int}


abbrev changed : List XReg := [.X0,.X8,.X14,.X17,.X19,.X20,.X21,.X22,.X23,.X30]

inductive Product (dst : Int64) (neg : Bool) : Int64 → CPU.State → Value × Bool → Prop where
  | ok {cpu v'} (held : Holds cpu v') (kind : v'.kind = .single) (positive : neg = false → v'.negative = false) :
      Product dst neg dst cpu (v',false)
  | overflow {cpu : CPU.State} (tag : cpu.get .X15 = 4) (sign : cpu.get .X23 = signWord neg) :
      Product dst neg textpc%L.powerOverflow cpu (Spec.MBF.largest .single neg,true)

def Times (n need gas : Nat) (pc dst : Int64) (s : CPU.State) (m : MachineState) (neg : Bool)
    (pair : Value × Bool) :=
  At n pc s m ∧ ∃ g ep t u, need ≤ g ∧ Frame s t changed ∧ At n ep t u ∧ CPU.PreservesUpper m.data u.data ∧
    Product dst neg ep t pair ∧
    Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u)

theorem Times.before {g : Nat} (last : Times n need g ep dst t u neg pair)
    (start : At n pc s m) (fr : Frame s t rs) (upper : CPU.PreservesUpper m.data u.data)
    (eq : Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u))
    (sub : rs ⊆ changed := by decide) : Times n need gas pc dst s m neg pair := by
  obtain ⟨_,j,ep',v,w,le,ft,out,k,h,e⟩ := last
  exact ⟨start,_,_,_,_,le,(fr.weaken sub).trans ft,out,upper.trans k,h,eq.trans e⟩

theorem Times.path (h : At n pc s m) (fr : Frame s t rs) (p : Path cost pc s ep t)
    (last : Product dst neg ep t pair) (enough : need+cost ≤ gas)
    (sub : rs ⊆ changed := by decide) : Times n need gas pc dst s m neg pair := by
  obtain ⟨i,rfl⟩ := splitGas gas cost
  obtain ⟨g,u,le,hu,k,eq⟩ := h.walk p i
  exact ⟨h,_,_,_,_,by omega,fr.weaken sub,hu,k,last,eq⟩

theorem empty (h : At n textpc%L.emptyProduct s m) (tag : s.get .X15 = 4)
    (ret : CPU.returnPC s .X30 = dst) (enough : need+4 ≤ gas) :
    Times n need gas textpc%L.emptyProduct dst s m neg (Spec.MBF.finish .single neg ⟨0,0⟩) := by
  have p := steps% L.emptyProduct .. L.emptyProduct_12 from s
  simp only [CPU.returnPC,get_put,reduceCtorEq,ite_false] at p
  unfold CPU.returnPC at ret
  rw [ret] at p
  have z : Spec.MBF.finish .single neg ⟨0,0⟩ = (Value.zero .single,false) := by cases neg <;> rfl
  rw [z]
  apply Times.path h (rs := changed) _ p (.ok _ rfl (fun _ => rfl)) enough
  · keep_registers
  exact ⟨by simp [get_put];rfl,by simp [get_put];exact tag,by simp [get_put];rfl,by simp [get_put];rfl⟩

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
