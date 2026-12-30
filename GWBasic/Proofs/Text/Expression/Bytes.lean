import GWBasic.Proofs.Text.Expression.Poll

/-! Full-address STRB for an offset inside a freshly allocated slot. -/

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

def field (off : Int64) (base : XReg := .X16) : Kraken.AArch64.AddrExpr := ⟨base,.imm ⟨.int64 off,none⟩⟩

theorem storeByte {r base : XReg} {off : Int64} (h : CPU.DataRep s d)
    (addr : s.get base + BitVec.ofInt 64 off.toInt = p)
    (val : CPU.byte (s.get r) = b) (slot : Mapped d p) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W32,.STRB r (field off base)⟩ =
      .ok ⟨writeByte d p b,pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc,pc+4⟩ (fun _ =>
    d.store (BitVec.ofInt 64 (((CPU.val d base).take 64).signed + off.toInt))
      (w := .W8) (((CPU.val d r).take 32).take 8) (fun u => .done ⟨u,pc+4⟩))) = _
  rw [Kraken.Effects.run,h.values]
  simp only [BitVec.take, BitVec.extractLsb'_eq_self,BitVec.signed,BitVec.ofInt_add,BitVec.ofInt_toInt,addr]
  exact High.putByte slot ((High.byte (s.get r)).trans (by rw [val])) (fun u => .done ⟨u,pc+4⟩)

theorem plus (h : n < 256) {j : Nat} (small : j < 256) :
    (ptr n + BitVec.ofNat 64 j).toNat = start n + j := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,position h,start];omega

theorem At.field {j : Nat} (h : At (n+1) pc s m) (small : n < 256) (smallJ : j < 256)
    (val : s.get .X16 = ptr n) (r : XReg) (value : CPU.byte (s.get r) = b)
    (gas : Nat) (instr : opcode pc = ⟨.W32,.STRB r (field (Int64.ofNat j))⟩ := by rfl)
    (bound : index pc < ImageIndex.codeSize := by decide +kernel)
    (endPC : addressOK ImageIndex.codeSize (pc+4) := by decide +kernel) :
    let addr := ptr n + BitVec.ofNat 64 j
    ∃ u, At (n+1) (pc+4) s u ∧ HasByte u.data addr b ∧ Kept n m.data u.data ∧
      (∀ q : Word, q ≠ addr → Mem.loadBytes u.data.dmem q 1 = Mem.loadBytes m.data.dmem q 1) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let addr := ptr n + BitVec.ofNat 64 j
  have pos : addr.toNat = start n + j := plus small smallJ
  have hi : addr.toNat < 139264 := by rw [pos,start];omega
  have mem := h.area.mapped addr (by rw [pos,start];omega) hi
  have offset : s.get .X16 + BitVec.ofInt 64 (Int64.ofNat j).toInt = addr := by
    rw [val,show BitVec.ofInt 64 (Int64.ofNat j).toInt = (Int64.ofNat j).toBitVec from
      BitVec.ofInt_toInt]
    rfl
  have step := storeByte (pc := pc) (h.rep.state.data.pc s.pc) offset value mem
  rw [←instr] at step
  obtain ⟨next,kept,eq⟩ := h.save (by omega : start n ≤ addr.toNat) hi step gas bound endPC
    (by rw [instr];exact nofun)
  refine ⟨_,next,High.getByte ..,kept,?_,eq⟩
  intro q ne
  have diff : q.toNat ≠ addr.toNat := mt BitVec.eq_of_toNat_eq ne
  exact High.apart (p := addr) (q := q) _ _ _ (by omega) (by omega)

end GWBasic.Proofs.Text.Expression.Temps
