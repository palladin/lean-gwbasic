import GWBasic.AArch64.Execution
import GWBasic.Proofs.AArch64.Checked

namespace GWBasic.AArch64.CPU

open GWBasic.Core
open GWBasic.AArch64.Machine
open Kraken.AArch64 (MachineState)

def transition (device : Device) (image : Machine.Image) : Transition State := fun s => do
  let some ins := image.code[index s.pc]? | throw "Invalid interpreter PC"
  let some spec := rule image.labels image.code.size (index s.pc) ins
    | throw "Unsupported command instruction"
  return (observe device image s.pc (byte (s.get .X0)), spec.eval s)

theorem transition_correct (device : Device) (g : Checked) {s t}
    (h : Represents s t) (hs : Safe g.image.code.size s) :
    ∃ e s' t', CPU.transition device g.image s = .ok (e, s') ∧
      Machine.transition device g.image t = .ok (e, t') ∧
      Represents s' t' ∧ Safe g.image.code.size s' := by
  obtain ⟨ins, fetch, supported⟩ := g.fetch hs
  unfold AArch64.supported at supported
  have checked := rule_supported supported
  obtain ⟨spec, rule_eq⟩ := Option.isSome_iff_exists.mp checked
  obtain ⟨t', action, rep, _, safe⟩ := spec.correct s t.data h.data hs g.bounds.2 rfl
  have act : step g.image t = .ok t' := by
    have same : (⟨t.data, s.pc⟩ : MachineState) = t := by rw [← h.pc]
    rw [same] at action
    simpa [step, h.pc, fetch] using action
  have out : t.data.regs.X0.toUInt8 = byte (s.get .X0) := by
    rw [← h.data.vars]
    rfl
  refine ⟨observe device g.image s.pc (byte (s.get .X0)), spec.eval s, t',
    ?_, ?_, rep, safe⟩
  · simp [CPU.transition, fetch, rule_eq]; rfl
  · simp [Machine.transition, act, h.pc, out, bind, Except.bind]; rfl

end GWBasic.AArch64.CPU
