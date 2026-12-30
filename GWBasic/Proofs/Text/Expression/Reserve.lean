import GWBasic.Proofs.Text.Expression.Allocate

/-! Any BL to the temporary string allocator returns the slot, its address and its tag. -/

namespace GWBasic.Proofs.Text.Expression.Temps

open Core AArch64 Interactive
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)
open High (Mapped HasByte writeByte)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {i p q : Word} {n a gas : Nat} {b : UInt8} {pc dst : Int64}

open Interactive.Entry (Frame get_put compared compared_ge)
open ImageIndex (pollPC)


abbrev allocated : List XReg := .X30 :: changes

theorem call (h : At n pc s m) (small : n < 256)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.temporary
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat) (plain : pc ≠ pollPC := by decide +kernel) :
    ∃ t b, Frame s t allocated ∧ At (n+1) dst t b ∧
      t.get .X17 = .ofNat 64 n ∧ t.get .X16 = ptr n ∧ t.get .X15 = 1 ∧
      HasByte b.data (ptr n) 0 ∧ Kept n m.data b.data ∧
      Console.cycle .terminal (gas+11) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨u,h₁,k₁,x₁⟩ := h.step bl (gas+10) plain
  obtain ⟨t,b,fr,after,idx,pos,tag,len,k₂,x₂⟩ := allocate h₁ small gas
  have link : CPU.returnPC (s.put .X30 dst.toUInt64.toBitVec) .X30 = dst := by
    unfold CPU.returnPC
    rw [get_put,ite_eq_left rfl]
  rw [link] at after
  exact ⟨t,b,(Frame.refl.put (by decide)).trans (fr.weaken (by decide)),after,idx,pos,tag,len,
    (Kept.upper k₁).trans k₂,x₁.trans x₂⟩
end GWBasic.Proofs.Text.Expression.Temps
