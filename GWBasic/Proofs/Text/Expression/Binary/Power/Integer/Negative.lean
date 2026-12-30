import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Quotient

/-! Use the exact division-by-zero diagnostic or run the digit divider on the nonzero accumulator. -/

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


theorem negative (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.integerReady_8 s m)
    (single : y.kind = .single) (num : Number .single (magnitude y) s)
    (sign : s.get .X23 = signWord y.negative) (enough : budget st xs+604 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (inverse y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have p := Path.step (textstep%L.integerReady_8 s)
  have cond : (s.get .X17 == 0) = true ↔ (magnitude y).m = 0 := by
    rw [beq_iff_eq,←BitVec.toNat_inj,num.mantissa];rfl
  simp only [cond] at p
  by_cases zero : (magnitude y).m = 0
  · rw [ite_eq_left zero] at p
    have q := extendStep (extendStep p (textstep%L.zeroPowerNegative _)) (textstep%L.zeroPowerNegative_4 _)
    have path : Concludes 3 textpc%L.integerReady_8 s (inverse y) := by
      rw [inverse,ite_eq_left zero]
      refine ⟨_,_,?_,q,.divide ?_ ?_⟩
      · keep_registers
      · simp [get_put];exact num.code
      simp [get_put]
    exact path.run repair pending k h (by omega) cont
  rw [ite_eq_right zero] at p
  have q := extendStep (extendStep (extendStep (extendStep p (textstep%L.integerReady_12 _)) (textstep%L.integerReady_16 _)) (textstep%L.integerReady_20 _)) (textstep%L.integerReady_24 _)
  simp only [get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,num.exponent] at q
  obtain ⟨j,rfl⟩ := splitGas gas 5
  obtain ⟨g,u,le,hu,upper,eq⟩ := h.machine.walk q j
  let t := ((s.put .X16 2147483648).put .X7 258).put .X14 (258 - BitVec.ofInt 64 (magnitude y).e)
  have f : Frame s t [.X7,.X14,.X16] := by unfold t;keep_registers
  have run := quotient (s := t) (y := y) ((f.reg _ (by decide)).trans num.code)
    ((f.reg _ (by decide)).trans sign) (by simp [t,get_put]) (by simp [t,get_put])
    (by rw [f.reg _ (by decide),num.mantissa]) single zero (gas := g) (need := budget st xs) (by omega)
  rw [eq]
  exact delivery repair pending k (h.move f hu upper) run cont

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
