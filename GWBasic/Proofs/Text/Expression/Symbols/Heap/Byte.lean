import GWBasic.Proofs.Text.Expression.Symbols.Heap.Store

/-! Two indexed byte stores implement the name copy and the zero-fill loop. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Kraken.AArch64 (MachineState XReg)
open Temps (At)

variable {pc dst : Int64} {s : CPU.State} {m u : MachineState} {gas n i p : Nat} {b : UInt8}
  {bs : List UInt8}

namespace Heap

open ImageIndex (opcode codeSize)
open Interactive.Entry (Writes)

variable {off : Nat}

theorem indexed (h : At n pc s m) {base reg off : XReg}
    (addr : s.get base + s.get off = .ofNat 64 i) (fit : i < 65536) (value : CPU.byte (s.get reg) = b)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.STRB reg (Temps.indexed base off)⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.write (.ofNat 64 i) b) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have run := Temps.storeIndexed (pc:=pc) rep reg base off addr value ⟨_,single rep fit rfl⟩
  rw [←ins] at run
  have updated := data rep (p:=i) (Writes.byte b) fit ⟨rfl,rfl,rfl⟩
  have kept := upper (bs:=[b]) (p:=i) m.data fit
  exact ⟨_,⟨Zero.represents h.rep updated rfl valid,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run bound (by rw [ins];exact nofun)⟩

theorem clear (h : At n textpc%L.zeroCell_4 s m)
    (addr : s.get .X27 + s.get .X16 = .ofNat 64 i) (fit : i < 65536) (gas : Nat) :
    ∃ u, At n textpc%L.zeroCell_8 (s.write (.ofNat 64 i) 0) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have run := Temps.storeZero (pc:=textpc%L.zeroCell_4) rep .X27 .X16 addr ⟨_,single rep fit rfl⟩
  have updated := data rep (p:=i) (Writes.byte 0) fit ⟨rfl,rfl,rfl⟩
  have kept := upper (bs:=[0]) (p:=i) m.data fit
  exact ⟨_,⟨Zero.represents (dst:=textpc%L.zeroCell_8) h.rep updated rfl,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run⟩

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
