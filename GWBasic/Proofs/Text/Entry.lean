import Lean.Elab.Tactic.Basic
import GWBasic.Proofs.Text.Devices
import GWBasic.Proofs.Text.Submission

/-! Follow a submitted command to the stack reset before scanning.
The two tests of byte 876 skip the LINE INPUT and INPUT continuations. -/

namespace GWBasic.Proofs.Text.Entry

open Core AArch64 Interactive
open Kraken.AArch64 (MachineData MachineState)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private def saved (m : DataMem) : DataMem :=
  Mem.storeBytes m 65936 ((262144 : Word).toBytes 8)

/-- Re-enter the command reader without resetting the program pointer,
current line or variables. The submission vector is at index zero. -/
def frameFrom (d : MachineData) (i : Nat) : MachineState := {
  pc := offset i
  data.dmem := if i ≥ 4 then saved d.dmem else d.dmem
  data.regs := {d.regs with
    X0 := if i = 2 then d.regs.X0 else if i = 3 ∨ i = 4 then 262144
      else if i = 8 ∨ i = 9 then 876 else 0
    X25 := 0, X26 := 65536, X27 := if i ≥ 9 then 876 else d.regs.X27, SP := 262144 }
  data.status := if i ≥ 11 then ⟨false, true, true, false⟩
    else if i ≥ 6 then ⟨true, false, false, false⟩
    else d.status
}

def frame (m : DataMem) := frameFrom {dmem := m}

theorem frame_low (m : DataMem) (a : Word) (ha : a.toNat < 65536) :
    Mem.loadBytes (frame m 12).data.dmem a 1 = Mem.loadBytes m a 1 := by
  change Mem.loadBytes (saved m) a 1 = _
  unfold saved
  apply loadBytes_disjoint
  · decide +kernel
  · omega
  · right
    change a.toNat + 1 ≤ 65936
    omega

theorem saved_slot (d : MachineData) :
    Mem.loadBytes (frameFrom d 12).data.dmem 65936 8 = some ((262144 : Word).toBytes 8) := by
  exact loadBytes_written d.dmem ((262144 : Word).toBytes 8) 65936 0 8
    (by decide +kernel) (by decide +kernel)

theorem frame_apart (d : MachineData) (p : Word) (n : Nat) (bound : p.toNat + n ≤ 262144)
    (apart : p.toNat + n ≤ 65936 ∨ 65944 ≤ p.toNat) :
    Mem.loadBytes (frameFrom d 12).data.dmem p n = Mem.loadBytes d.dmem p n := by
  change Mem.loadBytes (saved d.dmem) p n = _
  unfold saved
  apply loadBytes_disjoint
  · decide +kernel
  · omega
  · change 65944 ≤ p.toNat ∨ p.toNat + n ≤ 65936
    exact apart.symm

theorem workspace_slot :
    Mem.loadBytes Console.workspace.data.dmem 65936 8 = some (List.replicate 8 0) := by
  have read := loadBytes_written ∅ (List.replicate 262144 0) 0 65936 8
    (by rw [List.length_replicate]; decide) (by rw [List.length_replicate]; decide)
  simpa [-List.reduceReplicate, Console.workspace, List.drop_replicate, List.take_replicate]
    using read

private def op (i : Nat) := entryCode[i]?.getD ⟨.W64, .RET (Machine.reg .X30)⟩

private theorem store {bytes : List UInt8} (d : MachineData) (p : Int64)
    (mapped : Mem.loadBytes d.dmem 65936 8 = some bytes) :
    Kraken.Effects.run 0 (d.store 65936 (w := .W64) (262144 : Word)
      (fun u => .done ⟨u, p⟩)) = .ok ⟨{d with dmem := saved d.dmem}, p⟩ := by
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  erw [mapped]
  dsimp only
  split <;> rfl

private theorem load (d : MachineData) (p : Int64)
    (mapped : Mem.loadBytes d.dmem 876 1 = some [0]) :
    Kraken.Effects.run 0 (d.load 876 .W8 (fun x u =>
      .done ⟨{u with regs.X0 := UInt64.ofBitVec ((x.zeroExtend 32).zeroExtend 64)}, p⟩)) =
      .ok ⟨{d with regs.X0 := 0}, p⟩ := by
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [mapped]
  dsimp only
  split <;> rfl

-- Emit reflexivity directly. The kernel checks the arithmetic in the
-- concrete opcode, including all of the condition flags.
local elab "cpu_rfl" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let type ← Lean.Meta.whnf (← goal.getType)
  let some (_, lhs, _) := type.eq? | throwError "expected equality, found {type}"
  goal.assign (← Lean.Meta.mkEqRefl lhs)
  Lean.Elab.Tactic.replaceMainGoal []

private theorem execute (L : Kraken.Labels) (d : MachineData) {bytes : List UInt8}
    (mapped : Mem.loadBytes d.dmem 65936 8 = some bytes)
    (fresh : Mem.loadBytes d.dmem 876 1 = some [0])
    (i : Nat) (lo : 2 ≤ i) (hi : i < 12) :
    Machine.cpu L (frameFrom d i) (op i) = .ok (frameFrom d (i+1)) := by
  have wait : Mem.loadBytes (saved d.dmem) 876 1 = some [0] := by
    unfold saved
    rw [loadBytes_disjoint d.dmem _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    exact fresh
  have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cpu_rfl
  · exact store (frameFrom d 3).data 16 mapped
  · exact load (frameFrom d 4).data 20 wait
  · cpu_rfl
  · cpu_rfl
  · cpu_rfl
  · cpu_rfl
  · exact load (frameFrom d 9).data 40 wait
  · cpu_rfl
  · cpu_rfl

variable {code : Machine.Image} {poll : Int64}

private theorem step (loaded : Console.image = .ok (code, poll)) (device : Device)
    (d : MachineData) {bytes : List UInt8} (mapped : Mem.loadBytes d.dmem 65936 8 = some bytes)
    (fresh : Mem.loadBytes d.dmem 876 1 = some [0])
    (i : Nat) (lo : 2 ≤ i) (hi : i < 12) :
    Console.transition device code poll (frameFrom d i) = .ok (.internal, frameFrom d (i+1)) := by
  have fits : i < entryCode.length := by
    rw [show entryCode.length = 12 by decide +kernel]
    exact hi
  have pc : index (frameFrom d i).pc = i := by
    change index (offset i) = i
    exact (by decide +kernel : ∀ j : Fin 12, index (offset j.val) = j.val) ⟨i, hi⟩
  have fetch : code.code[index (frameFrom d i).pc]? = some (op i) := by
    rw [pc, entry_fetch loaded i fits, op, List.getElem?_eq_getElem fits]
    rfl
  apply internal_step loaded
  · rw [fetch]
    exact (by decide +kernel : ∀ j : Fin 12,
      some (op j.val) ≠ some ⟨.W64, .RET (Machine.reg .X30)⟩) ⟨i, hi⟩
  · rw [Machine.step, fetch]
    exact execute _ _ mapped fresh i lo hi

private theorem walk (loaded : Console.image = .ok (code, poll)) (device : Device)
    (d : MachineData) {bytes : List UInt8} (mapped : Mem.loadBytes d.dmem 65936 8 = some bytes)
    (fresh : Mem.loadBytes d.dmem 876 1 = some [0])
    (gas i n : Nat) (lo : 2 ≤ i) (last : i+n = 12) :
    Console.cycleWith (.ok (code, poll)) device (gas+n) (.running none (frameFrom d i)) =
    Console.cycleWith (.ok (code, poll)) device gas (.running none (frameFrom d 12)) := by
  induction n generalizing i with
  | zero => rw [Nat.add_zero] at last; subst i; rfl
  | succ n ih =>
    have next := ih (i+1) (by omega) (by omega)
    simp only [Console.cycleWith, Console.basicCycle, cycleUsing] at next ⊢
    rw [Nat.add_succ, advance, step loaded device d mapped fresh i lo (by omega)]
    exact next

/-- Repeated submissions reuse the same stack slot. The previous
contents do not matter as long as all eight bytes are mapped. -/
theorem prompt (device : Device) (t : MachineState) (pc : t.pc = 0)
    (base : t.data.regs.X25 = 0) (upper : t.data.regs.X26 = 65536)
    (stack : t.data.regs.SP = 262144) {bytes : List UInt8}
    (mapped : Mem.loadBytes t.data.dmem 65936 8 = some bytes)
    (fresh : Mem.loadBytes t.data.dmem 876 1 = some [0]) (gas : Nat) :
    Console.cycle device (gas+11) (.running none t) =
    Console.cycle device gas (.running none (frameFrom t.data 12)) := by
  have init : {t with pc := offset 2} = frameFrom t.data 2 := by
    rcases t with ⟨⟨regs, status, mem⟩, pc⟩
    cases regs
    simp only at base upper stack
    subst_vars
    rfl
  unfold Console.cycle
  generalize loaded : Console.image = p
  obtain _ | ⟨code, poll⟩ := p
  · rfl
  have next := walk loaded device t.data mapped fresh gas 2 10 (by decide) (by decide)
  simp only [Console.cycleWith, Console.basicCycle, cycleUsing] at next ⊢
  rw [Nat.add_succ, advance, submit_step loaded device t pc, init]
  exact next

/-- All first submissions reach the stack reset with the stack pointer saved,
without generating a request or polling for a break. -/
theorem first_line (device : Device) (line : List UInt8) (valid : LineOK line)
    (t : MachineState) (sent : Transferred Console.workspace line t) (gas : Nat) :
    Console.cycle device (gas+11) (.running none t) =
    Console.cycle device gas (.running none (frame t.data.dmem 12)) := by
  have bound := valid.bound
  unfold capacity at bound
  have mapped : Mem.loadBytes t.data.dmem 65936 8 = some (List.replicate 8 0) := by
    rw [sent.preserved _ _ (by change line.length < 65936; omega) (by decide)]
    exact workspace_slot
  have fresh : Mem.loadBytes t.data.dmem 876 1 = some [0] := by
    rw [sent.preserved _ _ (by change line.length < 876; omega) (by decide)]
    exact workspace_zero _ (by decide)
  have base : t.data.regs.X25 = 0 := by rw [sent.regs]; rfl
  have upper : t.data.regs.X26 = 65536 := by rw [sent.regs]; rfl
  have stack : t.data.regs.SP = 262144 := by rw [sent.regs]; rfl
  rw [prompt device t sent.entry base upper stack mapped fresh gas]
  have regs := sent.regs
  rcases t with ⟨⟨regs', flags', mem⟩, pc⟩
  change regs' = _ at regs
  subst regs'
  rfl

end GWBasic.Proofs.Text.Entry
