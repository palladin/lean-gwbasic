import GWBasic.Proofs.Text.Expression.Binary.Logic.Sign

/-! The signed negation, AND and OR instructions are checked directly against Kraken's register semantics. -/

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


def negation (r : XReg) : Kraken.AArch64.Instr := ⟨.W64,.SUB_s (reg r) zr ⟨reg r,0,.LSL⟩⟩

theorem negate (h : At n pc s m) (r : XReg) (gas : Nat) (ins : opcode pc = negation r := by rfl)
    (ok : AArch64.ordinary r := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put r (0 - s.get r)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  apply h.assign _ gas ok bound valid (by rw [ins];exact nofun)
  rw [ins]
  change @Except.ok String MachineState ⟨CPU.assign m.data r
    (0 - ((CPU.val m.data r).take 64 <<< (0 : Nat))),pc+4⟩ = _
  have values : CPU.val m.data r = s.get r := h.rep.state.data.vars r
  simp [BitVec.take,values]

def instruction (isAnd : Bool) : Kraken.AArch64.Instr :=
  if isAnd then ⟨.W64,.AND_s (reg .X17) (reg .X17) ⟨reg .X16,0,.LSL⟩⟩
  else ⟨.W64,.ORR_s (reg .X17) (reg .X17) ⟨reg .X16,0,.LSL⟩⟩

theorem calculate (h : At n pc s m) (isAnd : Bool) (gas : Nat)
    (ins : opcode pc = instruction isAnd := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put .X17 (combine isAnd (s.get .X17) (s.get .X16))) u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  apply h.assign _ gas (by decide) bound valid (by rw [ins];cases isAnd <;> exact nofun)
  rw [ins]
  have values : CPU.val m.data = s.get := (h.rep.state.data.pc s.pc).values
  cases isAnd
  · change @Except.ok String MachineState ⟨CPU.assign m.data .X17
      ((CPU.val m.data .X17).take 64 ||| ((CPU.val m.data .X16).take 64 <<< (0 : Nat))),pc+4⟩ = _
    simp [BitVec.take,values,combine]
  · change @Except.ok String MachineState ⟨CPU.assign m.data .X17
      ((CPU.val m.data .X17).take 64 &&& ((CPU.val m.data .X16).take 64 <<< (0 : Nat))),pc+4⟩ = _
    simp [BitVec.take,values,combine]

end Logic

end Binary

end GWBasic.Proofs.Text.Expression
