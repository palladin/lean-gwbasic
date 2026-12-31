import GWBasic.Proofs.Text.Expression.Calls.Access

namespace GWBasic.Proofs.Text.Expression.Calls

open Core AArch64 Interactive
open Kraken.AArch64 (MachineData MachineState XReg)
open Temps (At)
open ImageIndex (opcode codeSize)
open Machine (reg)

variable {s : CPU.State} {m u : MachineState} {d e : MachineData} {p q off n cap gas : Nat}
  {pc : Int64} {x y : Word} {r a b : XReg}

/-! Read and write two registers at a time, including the second eight-byte access. -/

theorem plus (p : Nat) : addr p + 8 = addr (p+8) := (BitVec.ofNat_add p 8).symm

def pair (d : MachineData) (p : Nat) (x y : Word) : MachineData :=
  High.write (High.write d (addr p) x) (addr (p+8)) y

theorem storePair (h : Space d p) (ok : p+off+16 ≤ 262144) (pc : Int64) (a b : XReg) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W64,.STP (reg a) (reg b) (atSP off)⟩ =
      .ok ⟨pair d (p+off) (CPU.val d a) (CPU.val d b),pc+4⟩ := by
  let i := BitVec.ofInt 64 ((d.regs.SP.toBitVec.take 64).signed + (Int64.ofNat off).toInt)
  change Kraken.Effects.run 0 ((atSP off).checkSPAlignment d (fun _ =>
    d.store i (w := .W64) ((CPU.val d a).take 64) (fun d' =>
      d'.store (i+8) (w := .W64) ((CPU.val d b).take 64) (fun e => .done ⟨e,pc+4⟩)))) = _
  rw [h.check]
  unfold i
  rw [h.offset (by omega),plus]
  simp only [BitVec.take, BitVec.extractLsb'_eq_self]
  rw [High.store (h.word (by omega) (by omega))]
  exact High.store ((h.write (p+off) (CPU.val d a)).word (by omega) (by omega))
    (fun e => .done ⟨e,pc+4⟩)

theorem loadPair (h : Space d p) (ok : off < 2^63) (pc : Int64) (a b : XReg)
    (l : Slot d (p+off) x) (r : Slot d (p+off+8) y) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W64,.LDP (reg a) (reg b) (atSP off)⟩ =
      .ok ⟨CPU.assign (CPU.assign d a x) b y,pc+4⟩ := by
  let i := BitVec.ofInt 64 ((d.regs.SP.toBitVec.take 64).signed + (Int64.ofNat off).toInt)
  change Kraken.Effects.run 0 ((atSP off).checkSPAlignment d (fun _ =>
    d.load i .W64 (fun v d' => d'.load (i+8) .W64
      (fun w e => .done ⟨CPU.assign (CPU.assign e a v) b w,pc+4⟩)))) = _
  rw [h.check]
  unfold i
  rw [h.offset ok,plus,load l,load r]
  rfl

theorem loadOne (h : Space d p) (ok : off < 2^63) (pc : Int64) (a : XReg)
    (l : Slot d (p+off) x) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W64,.LDR (reg a) (.addr (atSP off))⟩ =
      .ok ⟨CPU.assign d a x,pc+4⟩ := by
  let i := BitVec.ofInt 64 ((d.regs.SP.toBitVec.take 64).signed + (Int64.ofNat off).toInt)
  change Kraken.Effects.run 0 ((atSP off).checkSPAlignment d (fun _ =>
    d.load i .W64 (fun v e => .done ⟨CPU.assign e a v,pc+4⟩))) = _
  rw [h.check]
  unfold i
  rw [h.offset ok,load l]
  rfl

/-! Stack-pointer arithmetic preserves all ordinary registers and both halves of mapped memory. -/

section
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

end

/-! Connect paired stores to one physical console instruction while preserving the previous frame and all disjoint slots. -/

open Kraken.AArch64 (Instr)

def stp (a b : XReg) (off : Nat) : Instr := ⟨.W64,.STP (reg a) (reg b) (atSP off)⟩

theorem store (h : At n pc s m) (sp : Space m.data p) (a b : XReg) (off : Nat)
    (bound : p+off+16 ≤ cap) (hi : cap ≤ 262144) (gas : Nat)
    (op : opcode pc = stp a b off := by rfl)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) s u ∧ Space u.data p ∧ Preserved cap m.data u.data ∧
      Slot u.data (p+off) (s.get a) ∧ Slot u.data (p+off+8) (s.get b) ∧
      (∀ i v, i+8 ≤ 262144 → (i+8 ≤ p+off ∨ p+off+16 ≤ i) → Slot m.data i v → Slot u.data i v) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have act := storePair (off := off) sp (by omega) pc a b
  unfold stp at op
  have vars : CPU.val m.data = s.get := h.rep.state.data.values
  rw [←op,vars] at act
  let d := High.write m.data (addr (p+off)) (s.get a)
  have old := sp.lower
  have l : Preserved cap m.data d := Preserved.write _ (by omega) (by omega) hi
  have k := l.trans (Preserved.write (q := p+off+8) (s.get b) (by omega) (by omega) hi)
  have data : CPU.DataRep s d := High.data (h.rep.state.data.pc s.pc) _
    (by simp only [addr,BitVec.toNat_ofNat];omega) (by simp only [addr,BitVec.toNat_ofNat];omega)
  have data' := High.data (p := addr (p+off+8)) data (s.get b)
    (by simp only [addr,BitVec.toNat_ofNat];omega) (by simp only [addr,BitVec.toNat_ofNat];omega)
  refine ⟨_,⟨Zero.represents h.rep data' rfl next,k.area h.area⟩,(sp.write _ _).write _ _,k,
    ?_,High.read ..,?_,Zero.internal gas h.rep act code (by rw [op];exact nofun)⟩
  · have slot : Slot d (p+off) (s.get a) := High.read ..
    exact slot.after (by omega) (by omega) _
  · intro i v u sep hv
    exact (hv.after (p := p+off) u (by omega) _).after u (by omega) _

end GWBasic.Proofs.Text.Expression.Calls
