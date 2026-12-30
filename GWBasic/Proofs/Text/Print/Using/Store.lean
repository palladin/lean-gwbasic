import GWBasic.Proofs.Text.Print.Using.Render

/-! A field grows backwards below address 64640. Check the actual STRB through X19 and preserve every byte below the scratch region. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}


open ImageIndex (opcode codeSize)
open Entry (Writes)

theorem write (h : At n pc s m) (pos : s.get .X19 = .ofNat 64 i) (fit : i < 65536)
    (value : CPU.byte (s.get .X0) = b) (gas : Nat)
    (ins : opcode pc = ⟨.W32,.STRB XReg.X0 (Expression.Temps.field 0 .X19)⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.write (.ofNat 64 i) b) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have run : Machine.cpu ImageIndex.code.labels ⟨m.data,pc⟩ (opcode pc) =
      .ok ⟨Expression.Symbols.Heap.store m.data i [b],pc+4⟩ := by
    rw [ins]
    apply Expression.Temps.storeByte (base:=.X19) (off:=0) rep _ value
      ⟨_,Expression.Symbols.Heap.single rep fit rfl⟩
    rw [pos,show BitVec.ofInt 64 (0:Int64).toInt = 0#64 by decide,BitVec.add_zero]
  have updated := Expression.Symbols.Heap.data rep (p:=i) (Writes.byte b) fit ⟨rfl,rfl,rfl⟩
  have kept := Expression.Symbols.Heap.upper (bs:=[b]) (p:=i) m.data fit
  exact ⟨_,⟨Zero.represents h.rep updated rfl valid,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run bound (by rw [ins];exact nofun)⟩

end GWBasic.Proofs.Text.Print.Using
