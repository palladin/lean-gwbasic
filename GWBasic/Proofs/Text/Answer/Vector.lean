import GWBasic.Proofs.Text.Terminal.Word
import GWBasic.Proofs.Text.Evaluation.Focus

/-! Follow a submitted answer through the stack save and the first test of the answer flag. A line answer branches immediately, while a numeric answer proceeds to the second test. -/

namespace GWBasic.Proofs.Text.Answer

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}


open ImageIndex (code poll linked)

set_option maxRecDepth 8192

-- The kernel computes the concrete W32 comparison and flags.
local elab "compare_rfl" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let type ← Lean.Meta.whnf (← goal.getType)
  let some (_, lhs, _) := type.eq? | throwError "expected equality, found {type}"
  goal.assign (← Lean.Meta.mkEqRefl lhs)
  Lean.Elab.Tactic.replaceMainGoal []

def saveSP (d : MachineData) := High.write d 65936 262144

def checked (d : MachineData) (flag : UInt8) : MachineData :=
  {CPU.assign (saveSP d) .X0 (CPU.widen flag) with
    status := if flag = 2 then ⟨false,true,true,false⟩ else ⟨true,false,false,false⟩}

def destination (flag : UInt8) : Int64 := if flag = 2 then textpc%L.lineAnswer else textpc%L.submitLine_20

private theorem instruction (gas : Nat) (d : MachineData) (pc : Int64)
    (action : Machine.cpu code.labels ⟨d,pc⟩ (opcode pc) = .ok u)
    (bound : index pc < codeSize := by decide +kernel)
    (plain : opcode pc ≠ ⟨.W64, .RET (Machine.reg .X30)⟩ := by exact nofun) :
    Console.cycle .terminal (gas+1) (.running none ⟨d,pc⟩) =
      Console.cycle .terminal gas (.running none u) := by
  apply Statement.internal_cycle
  have ins := (ImageIndex.atPC pc bound).1
  apply internal_step linked
  · rw [ins];exact fun eq => plain (Option.some.inj eq)
  · rw [Machine.step,ins];exact action

private theorem move (d : MachineData) (sp : d.regs.SP = 262144) :
    Machine.cpu code.labels ⟨d,textpc%L.submitLine⟩ (opcode textpc%L.submitLine) =
      .ok ⟨CPU.assign d .X0 262144,textpc%L.submitLine_4⟩ := by
  obtain ⟨regs,flags,mem⟩ := d
  cases regs
  dsimp only at sp
  subst_vars
  compare_rfl

private theorem push (sp : d.regs.X0 = 262144) (base : d.regs.X26 = 65536)
    (slot : Zero.Mapped d 65936) :
    Machine.cpu code.labels ⟨d,textpc%L.submitLine_4⟩ (opcode textpc%L.submitLine_4) =
      .ok ⟨saveSP d,textpc%L.submitLine_8⟩ := by
  change Kraken.Effects.run 0 (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 400))
    (w := .W64) (d.regs.X0.toBitVec.take 64) (fun u => .done ⟨u,textpc%L.submitLine_8⟩)) = _
  rw [base,sp]
  exact High.store (value:=262144) slot (fun u => .done ⟨u,textpc%L.submitLine_8⟩)

private theorem load (base : d.regs.X25 = 0) (read : High.HasByte d 876 flag) :
    Machine.cpu code.labels ⟨d,textpc%L.submitLine_8⟩ (opcode textpc%L.submitLine_8) =
      .ok ⟨CPU.assign d .X0 (CPU.widen flag),textpc%L.submitLine_12⟩ := by
  change Kraken.Effects.run 0 (d.load (.ofInt 64 ((d.regs.X25.toBitVec.take 64).signed + 876))
    .W8 (fun x u => .done ⟨CPU.assign u .X0 ((x.zeroExtend 32).zeroExtend 64),textpc%L.submitLine_12⟩)) = _
  rw [base]
  have val : ((BitVec.ofBytes 8 [flag]).zeroExtend 32).zeroExtend 64 = CPU.widen flag :=
    (by decide +kernel : ∀ a : UInt8, ((BitVec.ofBytes 8 [a]).zeroExtend 32).zeroExtend 64 = CPU.widen a) flag
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [read]
  dsimp only
  split <;> rw [val] <;> rfl

theorem vector (entry : m.pc = 0) (base : m.data.regs.X25 = 0)
    (upper : m.data.regs.X26 = 65536) (sp : m.data.regs.SP = 262144)
    (slot : Zero.Mapped m.data 65936) (read : High.HasByte m.data 876 flag)
    (mode : flag = 1 ∨ flag = 2) (gas : Nat) :
    Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal gas
      (.running none ⟨checked m.data flag,destination flag⟩) := by
  rw [Statement.internal_cycle (submit_step linked .terminal m entry) (gas+5)]
  let d := CPU.assign m.data .X0 262144
  have mov := move m.data sp
  have byte : High.HasByte (saveSP d) 876 flag :=
    (High.other d _ _ (by decide) (by decide) (by decide)).trans read
  have cmp : Machine.cpu code.labels ⟨CPU.assign (saveSP d) .X0 (CPU.widen flag),textpc%L.submitLine_12⟩
      (opcode textpc%L.submitLine_12) = .ok ⟨checked m.data flag,textpc%L.submitLine_16⟩ := by
    rcases mode with rfl|rfl <;> compare_rfl
  have jump : Machine.cpu code.labels ⟨checked m.data flag,textpc%L.submitLine_16⟩
      (opcode textpc%L.submitLine_16) = .ok ⟨checked m.data flag,destination flag⟩ := by
    have target := ImageIndex.target "lineAnswer" textpc%L.lineAnswer (by decide +kernel)
    rcases mode with rfl|rfl
    · rfl
    · rw [destination,ite_eq_left rfl,←Kraken.Labels.label!_of_label? target];rfl
  exact (instruction (gas+4) _ _ mov).trans ((instruction (gas+3) _ _ (push (d:=d) rfl upper slot)).trans
    ((instruction (gas+2) _ _ (load (d:=saveSP d) base byte)).trans ((instruction (gas+1) _ _ cmp).trans
      (instruction gas _ _ jump))))

end GWBasic.Proofs.Text.Answer
