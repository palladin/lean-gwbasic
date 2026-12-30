import GWBasic.Proofs.Text.Zero
import GWBasic.Proofs.Text.Shared
import GWBasic.Proofs.Text.Devices

/-! Relate the full-width stores in clearVariables to the loaded image.
The logical byte CPU models the low memory touched by the scanner. -/

namespace GWBasic.Proofs.Text.Zero

open Core AArch64 ImageIndex
open Interactive.Entry (located)
open Kraken.AArch64 (MachineState MachineData)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {s : CPU.State} {u : MachineState} {d : MachineData} {pc dst : Int64}

theorem store {p : Word} (h : Mapped d p)
    (k : MachineData → Kraken.AArch64.Effects) :
    Kraken.Effects.run 0 (d.store p (w := .W64) (0 : Word) k) =
    Kraken.Effects.run 0 (k (word d p)) := by
  obtain ⟨_, ok⟩ := h
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  erw [ok]
  dsimp only
  split <;> rfl

theorem internal (gas : Nat) (rep : Block.Represents (located pc s) u)
    (action : Machine.cpu code.labels ⟨u.data, pc⟩ (opcode pc) = .ok ⟨d,dst⟩)
    (bound : index pc < codeSize := by decide +kernel)
    (plain : opcode pc ≠ ⟨.W64, .RET (Machine.reg .X30)⟩ := by exact nofun) :
    Console.cycle .terminal (gas+1) (.running none u) =
    Console.cycle .terminal gas (.running none ⟨d,dst⟩) := by
  have pos : u.pc = pc := rep.state.pc
  have ins := (atPC pc bound).1
  have step : Console.transition .terminal code poll u = .ok (.internal, ⟨d,dst⟩) := by
    apply internal_step linked
    · rw [pos, ins]; exact fun eq => plain (Option.some.inj eq)
    · rw [Machine.step, pos, ins]
      have eq : u = ⟨u.data, pc⟩ := by rw [← pos]
      exact (congrArg (fun t => Machine.cpu code.labels t (opcode pc)) eq).trans action
  rw [Block.physical_eq, Block.physical_eq, Block.physical, advance, step]
  rfl

theorem represents {v : CPU.State} (rep : Block.Represents (located pc s) u)
    (new : CPU.DataRep v d) (vars : v.vars = s.vars)
    (ok : addressOK codeSize dst := by decide +kernel) :
    Block.Represents (located dst v) ⟨d,dst⟩ := by
  refine ⟨⟨rfl, new.pc dst⟩, ?_⟩
  have h := rep.safe
  rw [size] at h ⊢
  refine ⟨ok, ?_, ?_, ?_, ?_⟩ <;>
    simp only [CPU.returnPC, CPU.State.get, located, vars] <;>
    first | exact h.lr | exact h.link | exact h.base | exact h.scratch

theorem store416 (base : d.regs.X26 = 65536) (h : Mapped d 65952) :
    Machine.cpu code.labels ⟨d,textpc%L.clearVariables⟩ (opcode textpc%L.clearVariables) =
      .ok ⟨word d 65952, textpc%L.clearVariables_4⟩ := by
  change Kraken.Effects.run 0
    (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 416)) (w := .W64) (0 : Word)
      (fun v => .done ⟨v,textpc%L.clearVariables_4⟩)) = _
  rw [base]
  exact store h (fun v => .done ⟨v,textpc%L.clearVariables_4⟩)

theorem store440 (base : d.regs.X26 = 65536) (h : Mapped d 65976) :
    Machine.cpu code.labels ⟨d,textpc%L.clearVariables_4⟩ (opcode textpc%L.clearVariables_4) =
      .ok ⟨word d 65976, textpc%L.clearVariables_8⟩ := by
  change Kraken.Effects.run 0
    (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 440)) (w := .W64) (0 : Word)
      (fun v => .done ⟨v,textpc%L.clearVariables_8⟩)) = _
  rw [base]
  exact store h (fun v => .done ⟨v,textpc%L.clearVariables_8⟩)

theorem addr (base : d.regs.X25 = 0) :
    Machine.cpu code.labels ⟨d,textpc%L.clearVariables_8⟩ (opcode textpc%L.clearVariables_8) =
      .ok ⟨{d with regs.X27 := 912}, textpc%L.clearVariables_12⟩ := by
  generalize eq : d.regs = regs at base
  cases d
  dsimp at eq
  subst regs
  rename_i r _ _
  cases r
  dsimp at base
  subst_vars
  rfl

def pair (d : MachineData) (p : Word) := word (word d p) (p+8)
def mirrorPair (s : CPU.State) (p : Word) := mirror (mirror s p) (p+8)

theorem pairStep {p : Word} (rep : CPU.DataRep s d) (bound : p.toNat + 16 ≤ 65536)
    (dst : Int64) :
    Kraken.Effects.run 0 (d.store p (w := .W64) (0 : Word) fun u =>
      u.store (p+8) (w := .W64) (0 : Word) fun v => .done ⟨v,dst⟩) =
      .ok ⟨pair d p,dst⟩ := by
  rw [store (low_mapped rep p (by omega))]
  exact store (low_mapped (data rep p) (p+8) (by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 by rfl]; omega))
    (fun v => .done ⟨v,dst⟩)

theorem stp0 (base : d.regs.X27 = 912) (rep : CPU.DataRep s d) :
    Machine.cpu code.labels ⟨d,textpc%L.clearVariables_12⟩ (opcode textpc%L.clearVariables_12) =
      .ok ⟨pair d 912, textpc%L.clearVariables_16⟩ := by
  let p := BitVec.ofInt 64 ((d.regs.X27.toBitVec.take 64).signed + 0)
  change Kraken.Effects.run 0 (d.store p (w := .W64) (0 : Word) fun u =>
    u.store (p+8) (w := .W64) (0 : Word) fun v => .done ⟨v,textpc%L.clearVariables_16⟩) = _
  unfold p
  rw [base]
  exact pairStep (p := 912) rep (by decide) _

theorem stp16 (base : d.regs.X27 = 912) (rep : CPU.DataRep s d) :
    Machine.cpu code.labels ⟨d,textpc%L.clearVariables_16⟩ (opcode textpc%L.clearVariables_16) =
      .ok ⟨pair d 928, textpc%L.clearVariables_20⟩ := by
  let p := BitVec.ofInt 64 ((d.regs.X27.toBitVec.take 64).signed + 16)
  change Kraken.Effects.run 0 (d.store p (w := .W64) (0 : Word) fun u =>
    u.store (p+8) (w := .W64) (0 : Word) fun v => .done ⟨v,textpc%L.clearVariables_20⟩) = _
  unfold p
  rw [base]
  exact pairStep (p := 928) rep (by decide) _

end GWBasic.Proofs.Text.Zero
