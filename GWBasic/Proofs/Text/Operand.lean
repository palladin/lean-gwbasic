import GWBasic.Proofs.Text.WordSteps

/-! Some instructions access the high workspace directly. Prove the
actual load against Kraken's mapped memory and expose its result as a
single register assignment to the symbolic instruction proofs. -/

namespace GWBasic.Proofs.Text.Block

open Core AArch64 Interactive ImageIndex
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {s : CPU.State} {m : MachineState} {pc dst : Int64} {r : XReg} {v : Word}

theorem assigned (rep : Represents (located pc s) m)
    (action : Machine.cpu code.labels ⟨m.data,pc⟩ (opcode pc) = .ok ⟨CPU.assign m.data r v,dst⟩)
    (gas : Nat) (ok : ordinary r := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (endPC : addressOK codeSize dst := by decide +kernel)
    (plain : opcode pc ≠ ⟨.W64, .RET (Machine.reg .X30)⟩ := by exact nofun) :
    Represents (located dst (s.put r v)) ⟨CPU.assign m.data r v,dst⟩ ∧
    CPU.PreservesUpper m.data (CPU.assign m.data r v) ∧
    Console.cycle .terminal (gas+1) (.running none m) =
      Console.cycle .terminal gas (.running none ⟨CPU.assign m.data r v,dst⟩) := by
  refine ⟨⟨⟨rfl,((rep.state.data.pc s.pc).put r v).pc _⟩,(rep.safe.put ok v).atPC ?_⟩,
    .assign _ _ _ ok.2.2.2.2.1,Zero.internal gas rep action bound plain⟩
  rw [size]
  exact endPC

def atReg (r : XReg) : Kraken.AArch64.AddrExpr := ⟨r,.imm ⟨.int64 0,none⟩⟩

private theorem extend (v : UInt8) :
    ((BitVec.ofBytes 8 [v]).zeroExtend 32).zeroExtend 64 = CPU.widen v := by
  revert v
  decide +kernel

theorem byteLoad {d : MachineData} {pc : Int64} (r a : XReg) {v : UInt8}
    (valid : Mem.loadBytes d.dmem (CPU.val d a) 1 = some [v]) :
    Machine.cpu code.labels ⟨d,pc⟩ ⟨.W32,.LDRB r (atReg a)⟩ =
      .ok ⟨CPU.assign d r (CPU.widen v),pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc, pc+4⟩ (fun _ =>
    d.load (BitVec.ofInt 64 (((CPU.val d a).take 64).signed + (0 : Int64).toInt)) .W8
      (fun x u => .done ⟨CPU.assign u r ((x.zeroExtend 32).zeroExtend 64),pc+4⟩))) = _
  rw [Kraken.Effects.run]
  simp only [BitVec.take, BitVec.extractLsb'_eq_self, BitVec.signed,
    show (0 : Int64).toInt = 0 from rfl, Int.add_zero, BitVec.ofInt_toInt]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [valid]
  dsimp only
  split <;> rw [extend] <;> rfl

end GWBasic.Proofs.Text.Block
