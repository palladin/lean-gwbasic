import GWBasic.Proofs.Text.Expression.Binary.Logic.Finish

/-! Convert a magnitude and a sign flag into a signed register, without touching unrelated registers. -/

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


theorem signedOperand (h : At n pc s m) (name : String) (dst : Int64) (r sign : XReg)
    (mag : (s.get r).toNat = l.toInt.natAbs) (sg : s.get sign = signWord (negative l)) (gas : Nat)
    (test : opcode pc = Control.ZeroBranch.instruction false sign name := by rfl)
    (lab : (name,dst) ∈ ImageIndex.labels := by decide +kernel)
    (ins : opcode (pc+4) = negation r := by rfl)
    (ok : AArch64.ordinary r := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (next : index (pc+4) < codeSize := by decide +kernel)
    (hit : addressOK codeSize dst := by decide +kernel)
    (miss : addressOK codeSize (pc+4) := by decide +kernel)
    (skip : pc+4+4 = dst := by rfl) :
    ∃ g t u, gas ≤ g ∧ Frame s t [r] ∧ At n dst t u ∧ t.get r = bits l ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,kb,x⟩ := h.branch false sign name dst (gas+1) test lab bound hit miss
  have eq := signed mag sg
  change (if Control.ZeroBranch.take false (s.get sign) then s.get r else 0-s.get r) = bits l at eq
  by_cases zero : Control.ZeroBranch.take false (s.get sign) = true
  · rw [ite_eq_left zero] at hb eq
    exact ⟨gas+1,s,b,by omega,.refl,hb,eq,kb,x⟩
  rw [ite_eq_right zero] at hb eq
  obtain ⟨u,last,ku,y⟩ := negate hb r gas ins ok next (by rw [skip];exact hit)
  rw [skip] at last
  exact ⟨gas,_,u,by omega,Frame.refl.put (by simp),last,by rw [get_put,ite_eq_left rfl];exact eq,
    kb.trans ku,x.trans y⟩

theorem operands (h : At n textpc%L.logicalOperands s m)
    (mag : (s.get .X16).toNat = l.toInt.natAbs) (sg : s.get .X3 = signWord (negative l))
    (right : Holds s (.integer r')) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X16,.X17] ∧ At n textpc%L.logicalRight t u ∧
      t.get .X16 = bits l ∧ t.get .X17 = bits r' ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨j,c,b,le,fc,hb,left,kb,x⟩ :=
    signedOperand h "logicalLeft" textpc%L.logicalLeft .X16 .X3 mag sg (gas+2)
  obtain ⟨i,rfl⟩ := splitGas j 2
  obtain ⟨g,t,u,lo,ft,last,ans,ku,y⟩ :=
    signedOperand (l := r') hb "logicalRight" textpc%L.logicalRight .X17 .X23
      (by rw [fc.reg _ (by decide)];exact right.2.2)
      ((fc.reg _ (by decide)).trans right.1) i
  exact ⟨g,t,u,by omega,(fc.weaken (by decide)).trans (ft.weaken (by decide)),last,
    (ft.reg _ (by decide)).trans left,ans,kb.trans ku,x.trans y⟩

end Logic

end Binary

end GWBasic.Proofs.Text.Expression
