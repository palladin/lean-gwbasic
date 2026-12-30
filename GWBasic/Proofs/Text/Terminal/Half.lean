import GWBasic.Proofs.Text.Terminal.Memory
import GWBasic.Proofs.Text.Expression.Symbols.Heap.Store
import GWBasic.Proofs.Text.Expression.Indexed

/-! The argument array holds three unsigned halfwords. The byte values 0 through 255 leave 256 free for omissions. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}

open High (storeBytes)
open Expression.Symbols (Heap.encode Heap.decode)
variable {off : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def atOffset (off : Nat) : Kraken.AArch64.AddrExpr :=
  ⟨XReg.X26,.imm ⟨.int64 (.ofNat off),none⟩⟩

theorem effective (base : d.regs.X26 = 65536) (small : off ≤ 496) :
    BitVec.ofInt 64 (((CPU.val d .X26).take 64).signed + (Int64.ofNat off).toInt) =
      .ofNat 64 (65536+off) := by
  have ok : (Int64.ofNat off).toInt = off := by
    change (BitVec.ofNat 64 off).toInt = _
    rw [← BitVec.ofInt_natCast,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [ok,BitVec.signed,BitVec.ofInt_add,BitVec.ofInt_toInt,BitVec.ofInt_natCast,BitVec.ofNat_add]
  change d.regs.X26.toBitVec.take 64 + _ = _
  rw [base];rfl

theorem rawHalf (base : d.regs.X26 = 65536) (small : off ≤ 496)
    (value : CPU.val d reg = .ofNat 64 i) (limit : i ≤ 256)
    (slot : ∃ bs, Mem.loadBytes d.dmem (.ofNat 64 (65536+off)) 2 = some bs) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W32,.STRH reg (atOffset off)⟩ =
      .ok ⟨storeBytes d (.ofNat 64 (65536+off)) (littleEndian i 2),pc+4⟩ := by
  obtain ⟨bs,ok⟩ := slot
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc,pc+4⟩ (fun _ =>
    d.store (BitVec.ofInt 64 (((CPU.val d .X26).take 64).signed + (Int64.ofNat off).toInt))
      (w := .W16) (((CPU.val d reg).take 32).take 16) (fun u => .done ⟨u,pc+4⟩))) = _
  rw [Kraken.Effects.run,effective base small,value]
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  rw [show Kraken.AArch64.MemWidth.W16.bytes = 2 from rfl,Heap.encode (by omega)]
  erw [ok]
  dsimp only
  split <;> rfl

theorem indexed (base : d.regs.X26 = 65536) (addr : CPU.val d .X2 = .ofNat 64 off)
    (value : CPU.val d .X17 = .ofNat 64 i) (limit : i ≤ 255)
    (slot : ∃ bs, Mem.loadBytes d.dmem (.ofNat 64 (65536+off)) 2 = some bs) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.screenField_48⟩ (opcode textpc%L.screenField_48) =
      .ok ⟨storeBytes d (.ofNat 64 (65536+off)) (littleEndian i 2),textpc%L.screenField_52⟩ := by
  obtain ⟨bs,ok⟩ := slot
  change Kraken.Effects.run 0 (d.store (BitVec.ofInt 64
    (((CPU.val d .X26).take 64).signed + (CPU.val d .X2).unsigned))
    (w := .W16) (((CPU.val d .X17).take 32).take 16)
    (fun u => .done ⟨u,textpc%L.screenField_52⟩)) = _
  have eq : BitVec.ofInt 64 (((CPU.val d .X26).take 64).signed + (CPU.val d .X2).unsigned) =
      .ofNat 64 (65536+off) := by
    rw [addr,BitVec.signed,BitVec.ofInt_add,BitVec.ofInt_toInt,BitVec.unsigned,
      BitVec.ofInt_natCast,BitVec.ofNat_add]
    change d.regs.X26.toBitVec.take 64 + _ = _
    rw [base, BitVec.ofNat_toNat];rfl
  rw [eq,value]
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  rw [show Kraken.AArch64.MemWidth.W16.bytes = 2 from rfl,Heap.encode (by omega)]
  erw [ok]
  dsimp only
  split <;> rfl

theorem load (base : d.regs.X26 = 65536) (small : off ≤ 496) (reg : XReg)
    (limit : i ≤ 256)
    (valid : Mem.loadBytes d.dmem (.ofNat 64 (65536+off)) 2 = some (littleEndian i 2)) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W32,.LDRH reg (atOffset off)⟩ =
      .ok ⟨CPU.assign d reg (.ofNat 64 i),pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc, pc+4⟩ (fun _ =>
    d.load (BitVec.ofInt 64 (((CPU.val d .X26).take 64).signed + (Int64.ofNat off).toInt)) .W16
      (fun x u => .done ⟨CPU.assign u reg ((x.zeroExtend 32).zeroExtend 64),pc+4⟩))) = _
  rw [Kraken.Effects.run,effective base small]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [valid]
  dsimp only
  split <;> rw [Heap.decode (by omega)] <;> rfl

end GWBasic.Proofs.Text.Terminal
