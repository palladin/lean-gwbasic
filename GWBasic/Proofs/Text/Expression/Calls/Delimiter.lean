import GWBasic.Proofs.Text.Expression.Binary.Indexed

/-! The zero byte isolates a nested argument from the outer operator stack. -/

namespace GWBasic.Proofs.Text.Expression.Calls

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Temps (At Area)
open ImageIndex (opcode codeSize)
open Machine (reg)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {p q off n cap gas : Nat} {pc dst : Int64} {x y : Word} {r a b : XReg}


theorem delimiter (h : At n textpc%L.argument_4 s m)
    (addr : s.get .X6 = .ofNat 64 p) (fit : p < 65536) (gas : Nat) :
    ∃ u, At n textpc%L.argument_8 (s.write (.ofNat 64 p) 0) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have mapped := data.mem (.ofNat 64 p) (by rw [BitVec.toNat_ofNat];omega)
  have run := Temps.storeZero (pc := textpc%L.argument_4) data .X25 .X6 (Binary.lowAddress h addr) ⟨_,mapped⟩
  have same : High.writeByte m.data (.ofNat 64 p) 0 = Machine.transfer m.data (.ofNat 64 p) 0 := by
    unfold Machine.transfer
    rw [small_mask fit];rfl
  rw [same] at run
  have kept := CPU.PreservesUpper.write m.data (.ofNat 64 p) 0
  exact ⟨_,⟨Zero.represents h.rep (data.write _ _) rfl (by decide +kernel),h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run (by decide +kernel) (by exact nofun)⟩

end GWBasic.Proofs.Text.Expression.Calls
