import GWBasic.Proofs.Text.Control.Origin

/-! Compare-and-branch tests a register without modifying the
condition flags. Both outcomes keep the entire workspace intact. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 ImageIndex Interactive
open Interactive.Entry (Frame located)
open Kraken.AArch64 (MachineData MachineState XReg Instr)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {s : CPU.State} {m : MachineState} {pc dst : Int64}

namespace ZeroBranch

def instruction (nonzero : Bool) (r : XReg) (name : String) : Instr :=
  if nonzero then ⟨.W64,.CBNZ (Machine.reg r) (.label name)⟩
  else ⟨.W64,.CBZ (Machine.reg r) (.label name)⟩

def take (nonzero : Bool) (x : Word) : Bool :=
  if nonzero then x != 0 else x == 0

theorem action {d : MachineData} {name : String} (val : CPU.DataRep s d)
    (label : code.labels.label? name = some dst) (nonzero : Bool) (r : XReg) (pc : Int64) :
    Machine.cpu code.labels ⟨d,pc⟩ (instruction nonzero r name) =
      .ok ⟨d,if take nonzero (s.get r) then dst else pc+4⟩ := by
  rw [←Kraken.Labels.label!_of_label? label,←val.vars]
  cases nonzero with
  | false =>
    change Kraken.Effects.run 0 (.require_exec_access ⟨pc,pc+4⟩ (fun _ =>
      if ((d.regs.getXReg r).toBitVec.take 64) == 0 then
        .done ⟨d,@Kraken.Labels.label! code.labels name⟩ else .done ⟨d,pc+4⟩)) = _
    by_cases test : (d.regs.getXReg r).toBitVec = 0#64 <;>
      simp [BitVec.take,take,test] <;> rfl
  | true =>
    change Kraken.Effects.run 0 (.require_exec_access ⟨pc,pc+4⟩ (fun _ =>
      if ((d.regs.getXReg r).toBitVec.take 64) != 0 then
        .done ⟨d,@Kraken.Labels.label! code.labels name⟩ else .done ⟨d,pc+4⟩)) = _
    by_cases test : (d.regs.getXReg r).toBitVec = 0#64 <;>
      simp [BitVec.take,take,test] <;> rfl

end ZeroBranch

theorem Active.branch (a : Active w env shadow loc lines pc s m)
    (nonzero : Bool) (r : XReg) (name : String) (dst : Int64) (gas : Nat)
    (ins : opcode pc = ZeroBranch.instruction nonzero r name := by rfl)
    (lab : (name,dst) ∈ labels := by decide +kernel)
    (bound : index pc < codeSize := by decide +kernel)
    (hit : addressOK codeSize dst := by decide +kernel)
    (miss : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ b, Active w env shadow loc lines
      (if ZeroBranch.take nonzero (s.get r) then dst else pc+4) s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have data : CPU.DataRep s m.data := a.here.rep.state.data.pc s.pc
  have run := ZeroBranch.action data (target _ _ lab) nonzero r pc
  rw [←ins] at run
  have ok : addressOK codeSize (if ZeroBranch.take nonzero (s.get r) then dst else pc+4) := by
    split <;> assumption
  have rep := Zero.represents a.here.rep data rfl ok
  have fr : Frame s s [] := .refl
  exact ⟨_,a.keep fr (a.toLive.move fr rep (.refl _)),
    Zero.internal gas a.here.rep run bound (by rw [ins];cases nonzero <;> exact nofun)⟩

end GWBasic.Proofs.Text.Control
