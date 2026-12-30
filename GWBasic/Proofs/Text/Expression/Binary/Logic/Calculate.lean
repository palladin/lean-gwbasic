import GWBasic.Proofs.Text.Expression.Binary.Logic.Operands

/-! Choose the instruction from the operator byte, compute the result and restore its sign and magnitude. -/

namespace GWBasic.Proofs.Text.Expression

namespace Binary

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

namespace Logic

open Interactive.Entry.Packed (Holds signWord width)
open Interactive.Entry.Scan.Extended.Arithmetic.IntDivision (negative)
variable {l r' : Int16} {isAnd : Bool} {v z : Word}

open Machine (reg zr)
open ImageIndex (opcode codeSize)
variable {r₁ r₂ : XReg}


def operation (andOp : Bool) : Infix := if andOp then .andBits else .orBits

verify_text L.logicalRight .. L.logicalRight_4
verify_text L.logicalRight_12 .. L.logicalRight_12

theorem order : combine isAnd (bits r') (bits l) = bits (result isAnd l r') := by
  rw [←combine_eq]
  cases isAnd
  · exact BitVec.or_comm ..
  · exact BitVec.and_comm ..

theorem calculateBoth (h : At n textpc%L.logicalRight s m)
    (left : s.get .X16 = bits l) (right : s.get .X17 = bits r')
    (op : s.get .X5 = CPU.widen (byte (operation isAnd))) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X17] ∧ At n textpc%L.logicalSign t u ∧
      t.get .X17 = bits (result isAnd l r') ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let c := compared s .X5 238
  have path := (silent (gas := 1) (textstep%L.logicalRight s)).trans
    (silent (gas := 0) (textstep%L.logicalRight_4 c))
  obtain ⟨b,hb,kb,x⟩ := h.path path (gas+2)
  have cond : c.equal = isAnd := by simp only [c,compared_eq,op];cases isAnd <;> rfl
  have val : combine isAnd (c.get .X17) (c.get .X16) = bits (result isAnd l r') := by
    simp only [c,get_compared,left,right,order]
  rw [cond] at hb
  cases isAnd with
  | false =>
    rw [ite_eq_left (by decide)] at hb
    obtain ⟨u,last,ku,y⟩ := calculate hb false (gas+1)
    exact ⟨gas+1,_,u,by omega,Frame.refl.cmp.put (by decide),last,
      by rw [get_put,ite_eq_left rfl];exact val,kb.trans ku,x.trans y⟩
  | true =>
    rw [ite_eq_right (by decide)] at hb
    obtain ⟨v,hv,kv,y⟩ := calculate hb true (gas+1)
    obtain ⟨u,last,ku,z⟩ := hv.step (textstep%L.logicalRight_12 _) gas
    exact ⟨gas,_,u,by omega,Frame.refl.cmp.put (by decide),last,
      by rw [get_put,ite_eq_left rfl];exact val,kb.trans (kv.trans ku),(x.trans y).trans z⟩

theorem execute (h : At n textpc%L.logicalOperands s m)
    (mag : (s.get .X16).toNat = l.toInt.natAbs) (sg : s.get .X3 = signWord (negative l))
    (right : Holds s (.integer r')) (op : s.get .X5 = CPU.widen (byte (operation isAnd))) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t (.X16::finalRegs) ∧ At n textpc%L.atomReady t u ∧
      Holds t (.integer (result isAnd l r')) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+16) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨j,c,b,le,fc,hb,left,rhs,kb,x⟩ := operands h mag sg right (gas+12)
  obtain ⟨i,rfl⟩ := splitGas j 4
  obtain ⟨f,d,v,lo,fd,hv,ans,kv,y⟩ := calculateBoth hb left rhs ((fc.reg _ (by decide)).trans op) i
  obtain ⟨k,rfl⟩ := splitGas f 8
  have code := (fd.reg .X15 (by decide)).trans ((fc.reg _ (by decide)).trans right.2.1)
  obtain ⟨g,t,u,low,ft,last,held,ku,z⟩ := finish hv ans code k
  exact ⟨g,t,u,by omega,((fc.weaken (by decide)).trans (fd.weaken (by decide))).trans
    (ft.weaken (by decide)),last,held,kb.trans (kv.trans ku),(x.trans y).trans z⟩

end Logic

end Binary

end GWBasic.Proofs.Text.Expression
