import GWBasic.Proofs.Text.Expression.Temporary
import GWBasic.Proofs.Interactive.Frame

/-! Local execution with any depth of the call stack. The allocating
routine changes the upper workspace without touching BASIC storage. -/

namespace GWBasic.Proofs.Text.Expression.Temps

open Core AArch64 Interactive
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)
open High (Mapped HasByte writeByte)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {i p q : Word} {n a gas : Nat} {b : UInt8} {pc dst : Int64}

open Interactive.Entry (Frame get_put compared compared_ge)
open ImageIndex (pollPC codeSize)

structure At (n : Nat) (pc : Int64) (s : CPU.State) (m : MachineState) : Prop where
  rep : Block.Represents (located pc s) m
  area : Area m.data n

theorem At.step (h : At n pc s m)
    (action : Block.atInstruction pc s = .ok (.internal,located dst t)) (gas : Nat)
    (plain : pc ≠ pollPC := by decide +kernel) :
    ∃ b, At n dst t b ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,step,rep,kept⟩ := Block.single h.rep plain action
  refine ⟨b,⟨rep,h.area.upper kept⟩,kept,?_⟩
  rw [Block.physical_eq, Block.physical_eq, Block.physical, advance, step]
  rfl

theorem At.assign {r : XReg} {v : Word} (h : At n pc s m)
    (action : Machine.cpu ImageIndex.code.labels ⟨m.data,pc⟩ (opcode pc) =
      .ok ⟨CPU.assign m.data r v,dst⟩)
    (gas : Nat) (ok : ordinary r := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (endPC : addressOK codeSize dst := by decide +kernel)
    (plain : opcode pc ≠ ⟨.W64, .RET (Machine.reg .X30)⟩ := by exact nofun) :
    ∃ b, At n dst (s.put r v) b ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨rep,kept,same⟩ := Block.assigned h.rep action gas ok bound endPC plain
  exact ⟨_,⟨rep,h.area.upper kept⟩,kept,same⟩

theorem At.save (h : At a pc s m) (lo : start n ≤ p.toNat) (hi : p.toNat < 139264)
    (action : Machine.cpu ImageIndex.code.labels ⟨m.data,pc⟩ (opcode pc) =
      .ok ⟨writeByte m.data p b,dst⟩) (gas : Nat)
    (bound : index pc < codeSize := by decide +kernel)
    (endPC : addressOK codeSize dst := by decide +kernel)
    (plain : opcode pc ≠ ⟨.W64, .RET (Machine.reg .X30)⟩ := by exact nofun) :
    At a dst s ⟨writeByte m.data p b,dst⟩ ∧ Kept n m.data (writeByte m.data p b) ∧
      Console.cycle .terminal (gas+1) (.running none m) =
        Console.cycle .terminal gas (.running none ⟨writeByte m.data p b,dst⟩) := by
  have data := High.dataByte (h.rep.state.data.pc s.pc) b
    (p := p) (by unfold start at lo;omega)
  have both := h.area.write lo hi b
  exact ⟨⟨Zero.represents h.rep data rfl endPC,both.1⟩,both.2,Zero.internal gas h.rep action bound plain⟩

theorem At.increment (h : At n textpc%L.temporary_16 s m)
    (value : s.get .X0 = .ofNat 64 (n+1)) (gas : Nat) :
    ∃ u, At (n+1) textpc%L.temporary_20 s u ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have eq : CPU.val m.data .X0 = .ofNat 64 (n+1) := (h.rep.state.data.vars .X0).trans value
  have data := High.data (h.rep.state.data.pc s.pc) (.ofNat 64 (n+1))
    (p := 65944) (by decide) (by decide)
  exact ⟨_,⟨Zero.represents (dst := textpc%L.temporary_20) h.rep data rfl,h.area.inc.1⟩,
    h.area.inc.2, Zero.internal gas h.rep (store h.area eq)⟩

end GWBasic.Proofs.Text.Expression.Temps
