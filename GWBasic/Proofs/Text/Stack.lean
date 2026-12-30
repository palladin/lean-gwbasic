import GWBasic.Proofs.Text.Accept

/-! The text interpreter reloads the stack pointer before printing Ok.
The load and SP write are real Kraken instructions outside the shared
low-memory subset. -/

namespace GWBasic.Proofs.Text.Reader

open Core AArch64 ImageIndex
open Interactive.Entry (located)
open Kraken.AArch64 (MachineState MachineData)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private def loaded (d : MachineData) : MachineState :=
  {data := {d with regs.X0 := 262144}, pc := textpc%L.ok_4}

private theorem reload (d : MachineData) (base : d.regs.X26 = 65536)
    (slot : Mem.loadBytes d.dmem 65936 8 = some ((262144 : Word).toBytes 8)) :
    Machine.cpu code.labels ⟨d, textpc%L.ok⟩ (opcode textpc%L.ok) = .ok (loaded d) := by
  change Kraken.Effects.run 0 (d.load (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 400)) .W64
    (fun x u => .done ⟨{u with regs.X0 := UInt64.ofBitVec x}, textpc%L.ok_4⟩)) = _
  rw [base]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [slot]
  dsimp only
  split <;> rfl

private def restored (d : MachineData) : MachineState :=
  {loaded d with pc := textpc%L.ok_8, data.regs.SP := 262144}

private theorem restore (d : MachineData) :
    Machine.cpu code.labels (loaded d) (opcode textpc%L.ok_4) = .ok (restored d) := by
  rfl

theorem restore_stack {s m v u gas sp} (r : Result s m textpc%L.ok v u sp) :
    ∃ b, Result s m textpc%L.ok_8 (v.put .X0 262144) b ∧
      Console.cycle .terminal (gas + 2) (.running none u) =
      Console.cycle .terminal gas (.running none b) := by
  have pc : u.pc = textpc%L.ok := r.rep.state.pc
  have ins := (atPC textpc%L.ok (by decide +kernel)).1
  have mov := (atPC textpc%L.ok_4 (by decide +kernel)).1
  have first : Console.transition .terminal code poll u = .ok (.internal, loaded u.data) := by
    apply internal_step linked
    · rw [pc, ins]; exact nofun
    · rw [Machine.step, pc, ins]
      have eq : u = ⟨u.data, textpc%L.ok⟩ := by rw [← pc]
      exact (congrArg (fun t => Machine.cpu code.labels t (opcode textpc%L.ok)) eq).trans
        (reload _ r.base r.slot)
  let b := restored u.data
  have next : Console.transition .terminal code poll (loaded u.data) = .ok (.internal, b) := by
    change code.code[index (loaded u.data).pc]? = _ at mov
    apply internal_step linked
    · rw [mov]; exact nofun
    · rw [Machine.step, mov]
      exact restore _
  have rep : Block.Represents (located textpc%L.ok_8 (v.put .X0 262144)) b := by
    have d := (r.rep.state.data.put .X0 262144).pc textpc%L.ok_8
    refine ⟨⟨rfl,⟨?_,d.mem,d.equal,d.ge,d.signedLT⟩⟩, ?_⟩
    · intro reg
      refine Eq.trans ?_ (d.vars reg)
      cases reg <;> rfl
    apply CPU.Safe.atPC (r.rep.safe.put (r := .X0) (by decide) 262144)
    rw [size]
    decide +kernel
  refine ⟨b, ⟨rep,r.base,rfl,r.slot,r.memory.trans ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩, ?_⟩
  rw [Block.physical_eq, Block.physical_eq, Block.physical, advance, first]
  dsimp only
  rw [advance, next]
  rfl

end GWBasic.Proofs.Text.Reader
