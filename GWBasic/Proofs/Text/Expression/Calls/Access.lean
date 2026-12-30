import GWBasic.Proofs.Text.Expression.Calls.Memory

/-! Reduce Kraken's aligned stack addresses to offsets in the current call frame. -/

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


open Kraken.AArch64 (AddrExpr Effects)

def atSP (off : Nat) : AddrExpr := ⟨.SP,.imm ⟨.int64 (.ofNat off),none⟩⟩

theorem Space.check (h : Space d p) (off : Nat) (k : Unit → Effects) :
    (atSP off).checkSPAlignment d k = k () := by
  have align : ¬ (d.regs.SP.toBitVec.take 64 % 16#64 != 0#64) = true := by
    rw [bne_iff_ne]
    intro contra
    apply contra
    rw [←BitVec.toNat_inj,BitVec.toNat_umod]
    have := h.upper
    have := h.aligned
    simp [BitVec.take,h.pointer,addr,Nat.mod_eq_of_lt (by omega : p < 2^64),h.aligned]
  change (if d.regs.SP.toBitVec.take 64 % 16#64 != 0#64 then _ else _) = _
  rw [ite_eq_right align]

theorem Space.offset (h : Space d p) (lo : off < 2^63) :
    BitVec.ofInt 64 ((d.regs.SP.toBitVec.take 64).signed + (Int64.ofNat off).toInt) =
      addr (p+off) := by
  rw [BitVec.signed,BitVec.ofInt_add,BitVec.ofInt_toInt]
  have ok : (Int64.ofNat off).toInt = off := by
    change (BitVec.ofNat 64 off).toInt = _
    rw [← BitVec.ofInt_natCast,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  simp [BitVec.take,h.pointer,ok,addr,BitVec.ofNat_add]

theorem Space.effective (h : Space d p) (lo : off < 2^63) (ls : Kraken.Labels) (z : Std.Rco Int64) :
    @AddrExpr.eval ls (atSP off) d z = (addr (p+off),d) := by
  exact congrArg (fun v => (v,d)) (h.offset lo)

theorem load {i : Word} (h : Mem.loadBytes d.dmem i 8 = some (x.toBytes 8))
    (k : Word → MachineData → Effects) :
    Kraken.Effects.run 0 (d.load i .W64 k) = Kraken.Effects.run 0 (k x d) := by
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [h]
  dsimp only
  have decode (v : Word) : BitVec.ofBytes 64 (v.toBytes 8) = v :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl v
  split <;> rw [decode] <;> rfl

end GWBasic.Proofs.Text.Expression.Calls
