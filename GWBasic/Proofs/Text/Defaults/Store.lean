import GWBasic.Proofs.Text.WordSteps

/-! DEFDBL writes the byte 8 at 912 plus the letter index. The
indexed STRB is checked against the actual loaded instruction. -/

namespace GWBasic.Proofs.Text.Defaults

open Core AArch64 Interactive ImageIndex
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState)

variable {s : CPU.State} {d : MachineData} {m : MachineState}

def pos (i : Nat) : Word := .ofNat 64 (912+i)

def write (s : CPU.State) (i : Nat) := s.write (pos i) 8

theorem store (rep : CPU.DataRep s d) (i : Nat) (small : i < 26)
    (base : s.get .X19 = 912) (idx : s.get .X3 = .ofNat 64 i) (val : s.get .X0 = 8) :
    Machine.cpu code.labels ⟨d,textpc%L.defLetter⟩ (opcode textpc%L.defLetter) =
      .ok ⟨Machine.transfer d (pos i) 8,textpc%L.defLetter_4⟩ := by
  change Kraken.Effects.run 0 (d.store
    (.ofInt 64 (((CPU.val d .X19).take 64).signed + (CPU.val d .X3).unsigned))
    (w := .W8) (((CPU.val d .X0).take 32).take 8)
    (fun u => .done ⟨u,textpc%L.defLetter_4⟩)) = _
  rw [rep.values,base,idx,val]
  have addr : ∀ j : Fin 26, BitVec.ofInt 64 (((912 : Word).take 64).signed +
      (BitVec.ofNat 64 j.val).unsigned) = pos j.val := by decide +kernel
  rw [addr ⟨i,small⟩]
  have mem := rep.mem (pos i) (by rw [pos,BitVec.toNat_ofNat];omega)
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access Machine.transfer
  rw [show Kraken.AArch64.MemWidth.W8.bytes = 1 from rfl,show mask (pos i) = pos i from small_mask (by omega)]
  erw [mem]
  dsimp only
  split <;> rfl

theorem written (h : Block.Represents (located textpc%L.defLetter s) m) (i : Nat) (small : i < 26)
    (base : s.get .X19 = 912) (idx : s.get .X3 = .ofNat 64 i) (val : s.get .X0 = 8) (gas : Nat) :
    ∃ b, Block.Represents (located textpc%L.defLetter_4 (write s i)) b ∧
      CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have data := h.state.data.pc s.pc
  exact ⟨_,Zero.represents h (data.write (pos i) 8) rfl, .write _ _ _,
    Zero.internal gas h (store data i small base idx val)⟩

end GWBasic.Proofs.Text.Defaults
