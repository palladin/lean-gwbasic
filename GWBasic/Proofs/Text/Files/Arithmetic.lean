import GWBasic.Proofs.Text.Files.CPU

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

def word (x : UInt8) := x.toUInt64.toBitVec.take 32

def flags (a b : UInt8) :=
  StatusFlags.subs (word a - word b) (word a) (word b)

theorem word_nat (a : UInt8) : (word a).toNat = a.toNat := by
  revert a
  decide +kernel

theorem same (a b : UInt8) : (flags a b).z = true ↔ a = b := by
  change (word a - word b == 0#32) = true ↔ _
  rw [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add, ← BitVec.toNat_inj, word_nat, word_nat]
  exact UInt8.toNat_inj

theorem is_zero (a : UInt8) : (word a == 0#32) = true ↔ a = 0 := by
  rw [beq_iff_eq, ← BitVec.toNat_inj, word_nat]
  change a.toNat = (0 : UInt8).toNat ↔ _
  exact UInt8.toNat_inj

def lower (a : UInt8) := a ||| 32

theorem fold (a : UInt8) : UInt64.ofBitVec (((word a) ||| 32#32).zeroExtend 64) =
    (lower a).toUInt64 := by
  revert a
  decide +kernel

theorem move32 (a : UInt8) : UInt64.ofBitVec ((0#32 ||| (word a <<< (0 : Nat))).zeroExtend 64) =
    a.toUInt64 := by
  revert a
  decide +kernel

theorem move64 (n : Nat) :
    UInt64.ofBitVec (0#64 ||| (n.toUInt64.toBitVec.take 64 <<< (0 : Nat))) = n.toUInt64 := by
  simp [BitVec.take]

theorem plus (n m : Nat) :
    UInt64.ofBitVec (n.toUInt64.toBitVec.take 64 + BitVec.ofNat 64 m) = (n+m).toUInt64 := by
  simp only [BitVec.take, BitVec.extractLsb'_eq_self]
  exact congrArg UInt64.ofBitVec (BitVec.ofNat_add n m).symm

theorem jump (d : MachineData) (p : Std.Rco Int64) (yes no : Int64) (q : Bool) :
    Kraken.Effects.run 0 (.require_exec_access p (fun _ =>
      if q then .done ⟨d, yes⟩ else .done ⟨d, no⟩)) =
      .ok ⟨d, if q then yes else no⟩ := by cases q <;> rfl

theorem atByte (line : List UInt8) (i j k : Nat) (verb b : UInt8) (f : StatusFlags)
    (base off : Nat) (p : Std.Rco Int64) (next : Int64)
    (ok : LineOK line) (fits : base + off ≤ line.length) :
    let d := data line i j k verb b f
    Kraken.Effects.run 0 (.require_exec_access p (fun _ =>
      d.load (BitVec.ofInt 64 ((base.toUInt64.toBitVec.take 64).signed + (off : Int))) .W8
        (fun v s => .done ⟨{s with regs.X4 := .ofBitVec ((v.zeroExtend 32).zeroExtend 64)},next⟩))) =
      .ok ⟨data line i j k verb (line[base+off]?.getD 0) f,next⟩ := by
  have addr : BitVec.ofInt 64 ((base.toUInt64.toBitVec.take 64).signed + (off : Int)) =
      BitVec.ofNat 64 (base+off) := by
    rw [BitVec.ofInt_add, BitVec.signed, BitVec.ofInt_toInt, BitVec.ofNat_add]
    simp [BitVec.take]
    rfl
  have val (a : UInt8) :
      UInt64.ofBitVec (((BitVec.ofBytes 8 [a]).zeroExtend 32).zeroExtend 64) = a.toUInt64 := by
    revert a
    decide +kernel
  dsimp only
  rw [Kraken.Effects.run, addr]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [mapped line ok fits]
  dsimp only
  split <;> rw [val] <;> rfl

end GWBasic.Proofs.Text.Files.Parser
