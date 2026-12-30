import GWBasic.Proofs.AArch64.Instructions

namespace GWBasic.AArch64.CPU

open GWBasic.AArch64.Machine

open Kraken.AArch64 (MachineData MachineState XReg AddrExpr)

set_option maxRecDepth 4096
variable {L : Kraken.Labels} {n i : Nat}

private theorem low_byte (v : Word) :
    ((v.take 32).take 8).toBytes 1 = [byte v] := by
  have cut : ((v.take 32).take 8) = (byte v).toBitVec := by
    simp [byte, BitVec.take,
      BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64)]
  rw [cut]
  exact (by decide +kernel : ∀ b : UInt8, b.toBitVec.toBytes 1 = [b]) _

private theorem load_byte (v : UInt8) :
    ((BitVec.ofBytes 8 [v]).zeroExtend 32).zeroExtend 64 = widen v := by
  revert v
  decide +kernel

def cell (off : Int64) : AddrExpr := ⟨XReg.X27, .imm ⟨.int64 off, none⟩⟩

private theorem load (d : MachineData) (p : Int64) (r : XReg) (v : UInt8)
    (valid : Mem.loadBytes d.dmem (val d .X27) 1 = some [v]) :
    cpu L ⟨d, p⟩ ⟨.W32, .LDRB r (cell 0)⟩ = .ok ⟨assign d r (widen v), p + 4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨p, p + 4⟩ (fun _ =>
    d.load (BitVec.ofInt 64 (((val d .X27).take 64).signed + (0 : Int64).toInt)) .W8
      (fun x u => .done ⟨assign u r ((x.zeroExtend 32).zeroExtend 64), p + 4⟩))) = _
  rw [Kraken.Effects.run]
  simp only [BitVec.take, BitVec.extractLsb'_eq_self, BitVec.signed,
    show (0 : Int64).toInt = 0 from rfl, Int.add_zero, BitVec.ofInt_toInt]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [valid]
  dsimp only
  split <;> rw [load_byte] <;> rfl

private theorem store (d : MachineData) (p : Int64) (r : XReg) (old : UInt8)
    (ha : mask (val d .X27) = val d .X27)
    (valid : Mem.loadBytes d.dmem (val d .X27) 1 = some [old]) :
    cpu L ⟨d, p⟩ ⟨.W32, .STRB r (cell 0)⟩ =
      .ok ⟨transfer d (val d .X27) (byte (val d r)), p + 4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨p, p + 4⟩ (fun _ =>
    d.store (BitVec.ofInt 64 (((val d .X27).take 64).signed + (0 : Int64).toInt))
      (w := .W8) (((val d r).take 32).take 8) (fun u => .done ⟨u, p + 4⟩))) = _
  rw [Kraken.Effects.run]
  have take (x : Word) : x.take 64 = x := by simp [BitVec.take]
  simp only [take, BitVec.signed, show (0 : Int64).toInt = 0 from rfl,
    Int.add_zero, BitVec.ofInt_toInt]
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  rw [show Kraken.AArch64.MemWidth.W8.bytes = 1 from rfl, low_byte]
  unfold transfer
  rw [ha]
  erw [valid]
  dsimp only
  split <;> rfl

theorem DataRep.mapped {s d} (hd : DataRep s d) (hs : Safe n s) :
    Mem.loadBytes d.dmem (val d .X27) 1 = some [s.read (s.get .X27)] := by
  rw [hd.values, ← hs.scratch]
  simpa [State.read, mask, BitVec.and_assoc] using hd.mem _ (mask_lt (s.get .X27))

def loadByte (r : XReg) (off : Int64) : Option (Rule L n i ⟨.W32, .LDRB r (cell off)⟩) :=
  if ok : i + 1 < n ∧ ordinary r ∧ off = 0 then
    some ⟨fun s => ({s with pc := s.pc + 4} : State).put r (widen (s.read (s.get .X27))), by
      intro s d hd hs bound hi
      subst i
      rw [ok.2.2, load d _ r _ (hd.mapped hs)]
      exact ⟨_, rfl, ⟨rfl, (hd.pc _).put _ _⟩,
        .assign d r _ ok.2.1.2.2.2.2.1, (hs.atPC (addressOK.next hs.pc bound ok.1)).put ok.2.1 _⟩⟩
  else none

def storeByte (r : XReg) (off : Int64) : Option (Rule L n i ⟨.W32, .STRB r (cell off)⟩) :=
  if ok : i + 1 < n ∧ off = 0 then
    some ⟨fun s => ({s with pc := s.pc + 4} : State).write (s.get .X27) (byte (s.get r)), by
      intro s d hd hs bound hi
      subst i
      rw [ok.2, store d _ r _ (by rw [hd.values, hs.scratch]) (hd.mapped hs), hd.values]
      exact ⟨_, rfl, ⟨rfl, (hd.pc _).write _ _⟩,
        .write d _ _, addressOK.next hs.pc bound ok.1, hs.lr, hs.link, hs.base, hs.scratch⟩⟩
  else none

end GWBasic.AArch64.CPU
