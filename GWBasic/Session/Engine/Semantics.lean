import GWBasic.Session.Engine.Branches
import GWBasic.Session.Engine.Bytes

namespace GWBasic.Session.Engine.Machine

open Kraken.AArch64 (MachineState XReg Instr RegOrSp RegOrZr RegWidth)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

@[match_pattern] abbrev reg {w : RegWidth} (r : XReg) : RegOrZr w := .low (.reg r) w
@[match_pattern] abbrev base {w : RegWidth} (r : XReg) : RegOrSp w := .low (.reg r) w
@[match_pattern] abbrev zr : RegOrZr .W64 := .low .XZR .W64

/-- Direct semantics of the Kraken instructions in Command.code. A new
operand form must have a simulation proof before the image is accepted. -/
def rule (L : Kraken.Labels) (n i : Nat) : (ins : Instr) → Option (Rule L n i ins)
  | ⟨.W64, .B (.label name)⟩ => jump name
  | ⟨.W64, .BL (.label name)⟩ => call name
  | ⟨.W64, .RET (reg r)⟩ => ret r
  | ⟨.W64, .B_cond .EQ (.label name)⟩ => branch name .EQ (·.equal) (fun h => h.equal)
  | ⟨.W64, .B_cond .NE (.label name)⟩ => branch name .NE (!·.equal) (fun h => congrArg (!·) h.equal)
  | ⟨.W64, .B_cond .CS (.label name)⟩ => branch name .CS (·.ge) (fun h => h.ge)
  | ⟨.W64, .B_cond .CC (.label name)⟩ => branch name .CC (!·.ge) (fun h => congrArg (!·) h.ge)
  | ⟨.W64, .MOVZ (reg r) (.int64 k) .LSL0⟩ =>
    writeReg r (fun _ => mask (imm k)) (by
      intro d p
      change @Except.ok String MachineState ⟨assign d r (mask (imm k) <<< (0 : Nat)), p + 4⟩ = _
      rw [BitVec.shiftLeft_zero])
  | ⟨.W64, .ORR_s (reg r) zr ⟨reg a, k, .LSL⟩⟩ => move r a k
  | ⟨.W64, .ADD_e (base .X27) (base .X25) (.ext ⟨⟨.W32, reg a⟩, ⟨.UXTH, .E0⟩⟩)⟩ => address a
  | ⟨.W32, .LDRB (reg r) ⟨base .X27, .imm ⟨.int64 k, none⟩⟩⟩ => loadByte r k
  | ⟨.W32, .STRB (reg r) ⟨base .X27, .imm ⟨.int64 k, none⟩⟩⟩ => storeByte r k
  | ⟨.W64, .ADD_e (base r) (base a) (.imm ⟨.int64 k, .S0⟩)⟩ =>
    writeReg r (fun get => get a + imm k) (by
      intro d p
      change @Except.ok String MachineState ⟨assign d r ((val d a).take 64 + imm k), p + 4⟩ = _
      simp [BitVec.take])
  | ⟨.W64, .SUB_e (base r) (base a) (.imm ⟨.int64 k, .S0⟩)⟩ =>
    writeReg r (fun get => get a - imm k) (by
      intro d p
      change @Except.ok String MachineState ⟨assign d r ((val d a).take 64 - imm k), p + 4⟩ = _
      simp [BitVec.take])
  | ⟨.W64, .SUBS_e zr (base a) (.imm ⟨.int64 k, .S0⟩)⟩ =>
    cmp a (fun _ => imm k) (by
      intro d p
      change @Except.ok String MachineState ⟨compare d ((val d a).take 64) (imm k), p + 4⟩ = _
      simp [BitVec.take])
  | ⟨.W64, .ADD_s (reg r) (reg a) ⟨reg b, k, .LSL⟩⟩ =>
    writeReg r (fun get => get a + (get b <<< k.toInt.toNat)) (by
      intro d p
      change @Except.ok String MachineState ⟨assign d r ((val d a).take 64 +
        ((val d b).take 64 <<< k.toInt.toNat)), p + 4⟩ = _
      simp [BitVec.take])
  | ⟨.W64, .SUB_s (reg r) (reg a) ⟨reg b, k, .LSL⟩⟩ =>
    writeReg r (fun get => get a - (get b <<< k.toInt.toNat)) (by
      intro d p
      change @Except.ok String MachineState ⟨assign d r ((val d a).take 64 -
        ((val d b).take 64 <<< k.toInt.toNat)), p + 4⟩ = _
      simp [BitVec.take])
  | ⟨.W64, .SUBS_s zr (reg a) ⟨reg b, k, .LSL⟩⟩ =>
    cmp a (fun get => get b <<< k.toInt.toNat) (by
      intro d p
      change @Except.ok String MachineState ⟨compare d ((val d a).take 64)
        ((val d b).take 64 <<< k.toInt.toNat), p + 4⟩ = _
      simp [BitVec.take])
  | ⟨.W64, .MADD (reg r) (reg a) (reg b) zr⟩ =>
    writeReg r (fun get => get a * get b) (by
      intro d p
      change @Except.ok String MachineState ⟨assign d r ((val d a).take 64 * (val d b).take 64 + 0),
        p + 4⟩ = _
      simp [BitVec.take])
  | ⟨.W64, .MADD (reg r) (reg a) (reg b) (reg c)⟩ =>
    writeReg r (fun get => get a * get b + get c) (by
      intro d p
      change @Except.ok String MachineState ⟨assign d r ((val d a).take 64 * (val d b).take 64 +
        (val d c).take 64), p + 4⟩ = _
      simp [BitVec.take])
  | ⟨.W64, .MSUB (reg r) (reg a) (reg b) (reg c)⟩ =>
    writeReg r (fun get => get c - get a * get b) (by
      intro d p
      change @Except.ok String MachineState ⟨assign d r ((val d c).take 64 -
        (val d a).take 64 * (val d b).take 64), p + 4⟩ = _
      simp [BitVec.take])
  | ⟨.W64, .UDIV (reg r) (reg a) (reg b)⟩ =>
    writeReg r (fun get => get a / get b) (by
      intro d p
      change @Except.ok String MachineState ⟨assign d r (if (val d b).take 64 == 0 then 0 else
        (val d a).take 64 / (val d b).take 64), p + 4⟩ = _
      by_cases z : val d b = 0#64 <;> simp [BitVec.take, z])
  | _ => none

end GWBasic.Session.Engine.Machine
