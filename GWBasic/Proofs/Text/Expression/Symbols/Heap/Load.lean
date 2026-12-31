import GWBasic.Proofs.Text.Expression.Symbols.Heap.Record

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Kraken.AArch64 (MachineData MachineState XReg)
open Spec (Datum)
open Temps (At)

variable {pc : Int64} {s : CPU.State} {m u : MachineState} {d : MachineData} {gas n a i p : Nat}
  {b : UInt8} {v : Datum} {k : Success}

namespace Heap

open ImageIndex (opcode codeSize)

variable {x : Word} {off : Nat}

/-! Decode a little-endian halfword from two bytes of the workspace. -/

theorem decode (fit : i < 65536) :
    ((BitVec.ofBytes 16 (littleEndian i 2)).zeroExtend 32).zeroExtend 64 = BitVec.ofNat 64 i := by
  have eq : Int.ofBytes (littleEndian i 2) = i := by
    change Int.ofBytes [i.toUInt8,(i >>> 8).toUInt8] = _
    rw [Int.ofBytes_cons,Int.ofBytes_cons,Nat.shiftRight_eq_div_pow]
    change (0 * 256 + ((i / 2^8 % 256 : Nat) : Int)) * 256 + ((i % 256 : Nat) : Int) = _
    omega
  rw [BitVec.ofBytes,eq,BitVec.ofInt_natCast]
  rw [←BitVec.toNat_inj]
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem single (data : CPU.DataRep s d) (lt : i < 65536) (value : s.read (.ofNat 64 i) = b) :
    Mem.loadBytes d.dmem (.ofNat 64 i) 1 = some [b] := by
  have mapped := data.mem (.ofNat 64 i) (by rw [BitVec.toNat_ofNat];omega)
  rw [CPU.State.read,small_mask lt] at value
  rw [value] at mapped
  exact mapped

theorem join {a b : UInt8} (h : Mem.loadBytes d.dmem x 1 = some [a])
    (k : Mem.loadBytes d.dmem (x+1) 1 = some [b]) :
    Mem.loadBytes d.dmem x 2 = some [a,b] := by
  simp [Mem.loadBytes,show List.range 1 = [0] from rfl,show List.range 2 = [0,1] from rfl,
    List.mapM_cons,List.mapM_nil] at h k ⊢
  simp [k]
  cases eq : d.dmem[x]? <;> simp [eq] at h ⊢
  exact h

theorem pair (data : CPU.DataRep s d) (fit : p+2 ≤ 65536) (buf : bytesAt s p (littleEndian i 2)) :
    Mem.loadBytes d.dmem (.ofNat 64 p) 2 = some (littleEndian i 2) := by
  have lo := single data (i:=p) (by omega) (buf 0 (by simp [littleEndian]))
  have hi := single data (i:=p+1) (by omega) (buf 1 (by simp [littleEndian]))
  rw [BitVec.ofNat_add] at hi
  exact join lo hi

/-! Physical LDRB and LDRH at the current record pointer. -/

theorem effective (data : CPU.DataRep s d) (pos : s.get .X27 = .ofNat 64 p) (lo : off < 2^63) :
    BitVec.ofInt 64 (((CPU.val d .X27).take 64).signed + (Int64.ofNat off).toInt) =
      .ofNat 64 (p+off) := by
  rw [BitVec.signed,BitVec.ofInt_add,BitVec.ofInt_toInt]
  have ok : (Int64.ofNat off).toInt = off := by
    change (BitVec.ofNat 64 off).toInt = _
    rw [← BitVec.ofInt_natCast,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  simp [BitVec.take,CPU.val,data.vars,pos,ok,BitVec.ofNat_add]

private theorem extend (v : UInt8) :
    ((BitVec.ofBytes 8 [v]).zeroExtend 32).zeroExtend 64 = CPU.widen v := by
  revert v
  decide +kernel

theorem raw8 (data : CPU.DataRep s d) (pos : s.get .X27 = .ofNat 64 p)
    (reg : XReg) (small : off < 2^63)
    (valid : Mem.loadBytes d.dmem (.ofNat 64 (p+off)) 1 = some [b]) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W32,.LDRB reg (CPU.cell (.ofNat off))⟩ =
      .ok ⟨CPU.assign d reg (CPU.widen b),pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc, pc+4⟩ (fun _ =>
    d.load (BitVec.ofInt 64 (((CPU.val d .X27).take 64).signed + (Int64.ofNat off).toInt)) .W8
      (fun x u => .done ⟨CPU.assign u reg ((x.zeroExtend 32).zeroExtend 64),pc+4⟩))) = _
  rw [Kraken.Effects.run,effective data pos small]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [valid]
  dsimp only
  split <;> rw [extend] <;> rfl

theorem load8 (h : At n pc s m) (pos : s.get .X27 = .ofNat 64 p) (reg : XReg) (off : Nat)
    (fit : p+off+1 ≤ 65536) (value : s.read (.ofNat 64 (p+off)) = b)
    (gas : Nat) (ins : opcode pc = ⟨.W32,.LDRB reg (CPU.cell (.ofNat off))⟩ := by rfl)
    (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put reg (CPU.widen b)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data := h.rep.state.data.pc s.pc
  have run := raw8 (pc:=pc) (off:=off) data pos reg (by omega) (single data (by omega) value)
  rw [←ins] at run
  exact h.assign run gas ok bound valid (by rw [ins];exact nofun)

theorem raw16 (data : CPU.DataRep s d) (pos : s.get .X27 = .ofNat 64 p)
    (reg : XReg) (small : off < 2^63) (limit : i < 65536)
    (valid : Mem.loadBytes d.dmem (.ofNat 64 (p+off)) 2 = some (littleEndian i 2)) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W32,.LDRH reg (CPU.cell (.ofNat off))⟩ =
      .ok ⟨CPU.assign d reg (.ofNat 64 i),pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc, pc+4⟩ (fun _ =>
    d.load (BitVec.ofInt 64 (((CPU.val d .X27).take 64).signed + (Int64.ofNat off).toInt)) .W16
      (fun x u => .done ⟨CPU.assign u reg ((x.zeroExtend 32).zeroExtend 64),pc+4⟩))) = _
  rw [Kraken.Effects.run,effective data pos small]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [valid]
  dsimp only
  split <;> rw [decode limit] <;> rfl

theorem load16 (h : At n pc s m) (pos : s.get .X27 = .ofNat 64 p) (reg : XReg) (off : Nat)
    (fit : p+off+2 ≤ 65536) (limit : i < 65536) (buf : bytesAt s (p+off) (littleEndian i 2))
    (gas : Nat) (ins : opcode pc = ⟨.W32,.LDRH reg (CPU.cell (.ofNat off))⟩ := by rfl)
    (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put reg (.ofNat 64 i)) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data := h.rep.state.data.pc s.pc
  have run := raw16 (pc:=pc) (off:=off) data pos reg (by omega) limit (pair data fit buf)
  rw [←ins] at run
  exact h.assign run gas ok bound valid (by rw [ins];exact nofun)

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
