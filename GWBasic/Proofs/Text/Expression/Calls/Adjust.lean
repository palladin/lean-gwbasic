import GWBasic.Proofs.Text.Expression.Calls.Access

/-! Stack-pointer arithmetic preserves all ordinary registers and both halves of mapped memory. -/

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


open Kraken.AArch64 (Instr)
def setSP (d : MachineData) (p : Nat) : MachineData :=
  {d with regs.SP := UInt64.ofBitVec (addr p)}

def push (off : Nat) : Instr := ⟨.W64,.SUB_e .SP .SP (.imm ⟨.int64 (.ofNat off),.S0⟩)⟩
def pop (off : Nat) : Instr := ⟨.W64,.ADD_e .SP .SP (.imm ⟨.int64 (.ofNat off),.S0⟩)⟩

theorem imm (off : Nat) : CPU.imm (.ofNat off) = addr off := by
  change BitVec.ofInt 64 (BitVec.ofNat 64 off).toInt = _
  rw [BitVec.ofInt_toInt];rfl

theorem sub (h : Space d p) (ok : off ≤ p) (pc : Int64) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ (push off) = .ok ⟨setSP d (p-off),pc+4⟩ := by
  change @Except.ok String MachineState
    ⟨{d with regs.SP := UInt64.ofBitVec ((d.regs.SP.toBitVec.take 64) - CPU.imm (.ofNat off))},pc+4⟩ = _
  have := h.upper
  simp only [BitVec.take,BitVec.extractLsb'_eq_self,imm,h.pointer,addr,BitVec.ofNat_sub_ofNat_of_le _ _
    (by omega : off < 2^64) ok]
  rfl

theorem add (h : Space d p) (off : Nat) (pc : Int64) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ (pop off) = .ok ⟨setSP d (p+off),pc+4⟩ := by
  change @Except.ok String MachineState
    ⟨{d with regs.SP := UInt64.ofBitVec ((d.regs.SP.toBitVec.take 64) + CPU.imm (.ofNat off))},pc+4⟩ = _
  simp only [BitVec.take,BitVec.extractLsb'_eq_self,imm,h.pointer,addr,BitVec.ofNat_add_ofNat]
  rfl

theorem adjust (h : At n pc s m) (sp : Space m.data p) (lo : 196608 ≤ q)
    (hi : q ≤ 262144) (align : q % 16 = 0)
    (action : Machine.cpu ImageIndex.code.labels ⟨m.data,pc⟩ (opcode pc) = .ok ⟨setSP m.data q,pc+4⟩)
    (gas : Nat) (bound : index pc < codeSize := by decide +kernel)
    (endPC : addressOK codeSize (pc+4) := by decide +kernel)
    (plain : opcode pc ≠ ⟨.W64, .RET (reg .X30)⟩ := by exact nofun) :
    ∃ u, At n (pc+4) s u ∧ Space u.data q ∧ Preserved cap m.data u.data ∧
      (∀ i v, Slot m.data i v → Slot u.data i v) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have data : CPU.DataRep s (setSP m.data q) :=
    ⟨by intro r;rw [←rep.vars];cases r <;> rfl,rep.mem,rep.equal,rep.ge,rep.signedLT⟩
  have area := h.area
  refine ⟨_,⟨Zero.represents h.rep data rfl endPC,⟨area.base,area.count,area.mapped⟩⟩,
    ⟨rfl,lo,hi,align,sp.mapped⟩,⟨rfl,fun _ _ _ _ _ => rfl⟩,fun _ _ h => h,Zero.internal gas h.rep action bound plain⟩

end GWBasic.Proofs.Text.Expression.Calls
