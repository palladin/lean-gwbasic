import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.State

/-! For every nonterminal bit the loop resets the sign before squaring. Only the magnitude of the initial seed is needed. -/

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


theorem squaring (h : At n textpc%L.integerBit s m) (state : State s x power (i+1)) (lo : i < 16)
    (single : y.kind = .single) (num : Number .single (magnitude y) s) (enough : need+55 ≤ gas) :
    Times n need gas textpc%L.integerBit textpc%L.integerBit_24 s m false (Value.binary .times y y) := by
  have p := steps% L.integerBit .. L.integerBit_4 from s
  simp only [get_put,ite_true,state.bits,nextBits power lo] at p
  rw [ite_eq_right (by rw [beq_iff_eq];exact continues power (by omega))] at p
  have q := extendStep (extendStep (extendStep (extendStep p (textstep%L.integerBit_8 _)) (textstep%L.integerBit_12 _)) (textstep%L.integerBit_16 _)) (textstep%L.integerBit_20 _)
  let t := (((((s.put .X0 (bitsOf power i)).put .X23 0).put .X17 (s.get .X17*s.get .X17)).put
    .X14 (s.get .X14+s.get .X14))).put .X30 textpc%L.integerBit_24
  have f : Frame s t changed := by unfold t;keep_registers
  have path : Path 6 textpc%L.integerBit s textpc%L.roundedProduct t := by
    simp only [get_put,reduceCtorEq,ite_false,BitVec.shiftLeft_zero] at q
    exact q
  obtain ⟨j,rfl⟩ := splitGas gas 6
  obtain ⟨g,u,le,hu,k,eq⟩ := h.walk path j
  have sq := times hu single single ((f.reg _ (by decide)).trans state.width)
    (by simp [t,get_put,signWord]) (by simp [t,get_put,num.exponent])
    (by simp [t,get_put];exact productWord single single num.mantissa num.mantissa)
    (dst := textpc%L.integerBit_24) (by simp [CPU.returnPC,t,get_put];rfl)
    (by decide +kernel) (need := need) (gas := g) (by omega)
  rw [bne_self_eq_false] at sq
  exact sq.before h f k eq

theorem multiplyBase (h : At n textpc%L.integerBit_32 s m) (state : State s x power (i+1))
    (single : y.kind = .single) (num : Number .single (magnitude y) s) (pos : y.negative = false)
    (enough : need+53 ≤ gas) :
    Times n need gas textpc%L.integerBit_32 textpc%L.skipProduct s m (y.negative != x.negative)
      (Value.binary .times y x) := by
  have q := steps% L.integerBit_32 .. L.integerBit_44 from s
  let t := (((s.put .X23 (signWord x.negative)).put .X17 (s.get .X17*s.get .X7)).put
    .X14 (s.get .X14+s.get .X5)).put .X30 textpc%L.skipProduct
  have f : Frame s t changed := by unfold t;keep_registers
  have path : Path 4 textpc%L.integerBit_32 s textpc%L.roundedProduct t := by
    simp only [get_put,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,state.both,baseSign] at q
    exact q
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨g,u,le,hu,k,eq⟩ := h.walk path j
  have multiply := times hu single state.single ((f.reg _ (by decide)).trans state.width)
    (by simp [t,get_put,pos]) (by simp [t,get_put,num.exponent,state.expo])
    (by simp [t,get_put];exact productWord single state.single num.mantissa state.mant)
    (dst := textpc%L.skipProduct) (by simp [CPU.returnPC,t,get_put];rfl)
    (by decide +kernel) (need := need) (gas := g) (by omega)
  exact multiply.before h f k eq

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
