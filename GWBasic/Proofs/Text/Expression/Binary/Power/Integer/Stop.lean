import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Negative

/-! At the stop bit, return the accumulator unchanged for a nonnegative exponent and invert it for a negative exponent. -/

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


theorem finish (h : State s x power 0) :
    ∃ t, Frame s t [.X0,.X3] ∧ Path 4 textpc%L.integerBit s
      (if power < 0 then textpc%L.integerReady_8 else textpc%L.atomReady) t := by
  have p := steps% L.integerBit .. L.integerBit_4 from s
  simp only [get_put,ite_true,h.bits,done,beq_self_eq_true] at p
  have q := extendStep (extendStep p (textstep%L.integerReady _)) (textstep%L.integerReady_4 _)
  simp only [get_put,ite_true,reduceCtorEq,ite_false,h.both,exponentSign] at q
  split
  · rename_i neg
    rw [decide_eq_true neg] at q
    refine ⟨_,?_,q⟩
    keep_registers
  · rename_i pos
    rw [decide_eq_false pos] at q
    refine ⟨_,?_,q⟩
    keep_registers

theorem stop (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.integerBit s m)
    (state : State s x power 0) (single : y.kind = .single) (num : Number .single (magnitude y) s)
    (sign : s.get .X23 = signWord y.negative) (enough : budget st xs+608 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (integer.go x power 0 y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨t,fr,path⟩ := finish state
  obtain ⟨i,rfl⟩ := splitGas gas 4
  obtain ⟨g,u,le,hu,upper,eq⟩ := h.machine.walk path i
  have sg := (fr.reg _ (by decide : XReg.X23 ∉ [XReg.X0,.X3])).trans sign
  rw [eq,integer.go]
  split
  · rename_i lt
    rw [ite_eq_left lt] at hu
    rw [inverseSpec single]
    exact negative repair pending k (h.move fr hu upper) single (num.frame fr) sg (by omega) cont
  · rename_i ge
    rw [ite_eq_right ge] at hu
    have held : Holds t y := by
      refine ⟨sg,?_⟩
      cases y with
      | integer | double => cases single
      | single => exact num.frame fr
    exact cont (h.move fr hu upper) ⟨.num held,fun _ => nofun⟩ (by omega)

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
