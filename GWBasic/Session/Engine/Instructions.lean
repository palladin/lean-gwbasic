import GWBasic.Session.Engine.Invariant
import Std.Tactic.BVDecide

/-! Block semantics proved against Kraken's instruction interpreter. -/

namespace GWBasic.Session.Engine.Machine

open Kraken.AArch64 (MachineData MachineState Reg64s XReg StatusFlags)

set_option maxRecDepth 4096
variable (d : MachineData) (p : Int64) (r a b : Var)

def val (d : MachineData) (r : Var) : Word := (d.regs.getXReg (reg r)).toBitVec

private theorem next : p + 4 + 4 = p + 8 := by rw [Int64.add_assoc]; rfl

theorem nop_first (i : Kraken.AArch64.Instr) :
    execute ⟨d, p⟩ (nop, i) = cpu ⟨d, p + 4⟩ i := by rfl

private theorem immediate (v : UInt16) :
    (BitVec.ofInt 64 (Int64.ofNat v.toNat).toInt &&& 65535#64) = v.toUInt64.toBitVec := by
  change (BitVec.ofInt 64 (Int64.ofNat v.toNat).toBitVec.toInt &&& 65535#64) = _
  rw [BitVec.ofInt_toInt]
  rw [← BitVec.toNat_inj, BitVec.toNat_and,
    show (Int64.ofNat v.toNat).toBitVec = BitVec.ofNat 64 v.toNat by simp, BitVec.toNat_ofNat]
  have small : v.toNat < 2 ^ 64 := by have := v.toNat_lt; omega
  rw [Nat.mod_eq_of_lt small]
  change v.toNat &&& (2^16 - 1) = _
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow v.toNat_lt]
  simp

theorem set (v : UInt16) :
    execute ⟨d, p⟩ (lower (.set r v)) =
      .ok ⟨assign d r v.toUInt64.toBitVec, p + 8⟩ := by
  change @Except.ok String MachineState ⟨assign d r ((BitVec.ofInt 64 (Int64.ofNat v.toNat).toInt &&& 65535#64)
    <<< (0 : Nat)), p + 4 + 4⟩ = _
  rw [immediate, BitVec.shiftLeft_zero, next]

theorem copy : execute ⟨d, p⟩ (lower (.copy r a)) =
    .ok ⟨assign d r (val d a), p + 8⟩ := by
  change @Except.ok String MachineState ⟨assign d r (0 + ((val d a).take 64 <<< (0 : Nat))), p + 4 + 4⟩ = _
  simp [BitVec.take, next]

theorem add : execute ⟨d, p⟩ (lower (.add r a b)) =
    .ok ⟨assign d r (val d a + val d b), p + 8⟩ := by
  change @Except.ok String MachineState ⟨assign d r ((val d a).take 64 + ((val d b).take 64 <<< (0 : Nat))),
    p + 4 + 4⟩ = _
  simp [BitVec.take, next]

theorem sub : execute ⟨d, p⟩ (lower (.sub r a b)) =
    .ok ⟨assign d r (val d a - val d b), p + 8⟩ := by
  change @Except.ok String MachineState ⟨assign d r ((val d a).take 64 - ((val d b).take 64 <<< (0 : Nat))),
    p + 4 + 4⟩ = _
  simp [BitVec.take, next]

theorem mul : execute ⟨d, p⟩ (lower (.mul r a b)) =
    .ok ⟨assign d r (val d a * val d b), p + 8⟩ := by
  change @Except.ok String MachineState ⟨assign d r ((val d a).take 64 * (val d b).take 64 + 0),
    p + 4 + 4⟩ = _
  simp [BitVec.take, next]

theorem div : execute ⟨d, p⟩ (lower (.div r a b)) =
    .ok ⟨assign d r (val d a / val d b), p + 8⟩ := by
  change @Except.ok String MachineState ⟨assign d r (if (val d b).take 64 == 0 then 0 else
    (val d a).take 64 / (val d b).take 64), p + 4 + 4⟩ = _
  by_cases z : val d b = 0#64 <;> simp [BitVec.take, next, z]

theorem jump (dest : Int64) :
    execute ⟨d, p⟩ (lower (.jump dest)) = .ok ⟨d, dest⟩ := by
  change @Except.ok String MachineState ⟨d, dest + 0⟩ = _
  rw [Int64.add_zero]

theorem call (dest : Int64) :
    execute ⟨d, p⟩ (lower (.call dest)) =
      .ok ⟨assign d .lr (p + 8).toUInt64.toBitVec, dest⟩ := by
  change @Except.ok String MachineState ⟨assign d .lr (BitVec.ofInt 64 (p + 4 + 4).toInt), dest + 0⟩ = _
  rw [next, Int64.add_zero]
  change @Except.ok String MachineState ⟨assign d .lr (BitVec.ofInt 64 (p + 8).toBitVec.toInt), dest⟩ = _
  rw [BitVec.ofInt_toInt]
  rfl

theorem ret :
    cpu ⟨d, p⟩ (wide (.RET (reg r))) =
      .ok ⟨d, Int64.ofUInt64 (UInt64.ofBitVec (val d r))⟩ := by
  change @Except.ok String MachineState ⟨d, Int64.ofInt ((val d r).take 64).signed⟩ = _
  simp [BitVec.take, BitVec.signed]
  rfl

private def flags (x y : Word) := StatusFlags.subs (w := 64) (x - y) x y

private theorem carry (x y : Word) : (flags x y).c = decide (y ≤ x) := by
  change ((x - y).unsigned == x.unsigned - y.unsigned) = _
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, BitVec.le_def]
  unfold BitVec.unsigned
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  omega

private theorem condition (t : Test) (x y : Word) :
    (cond t).interp (flags x y) = t.holds x y := by
  have z : (flags x y).z = (x == y) := by
    change (x - y == 0#64) = (x == y)
    bv_decide
  cases t <;> simp [Test.holds, cond, carry, z, bne]
  bv_decide

def compare (d : MachineData) (x y : Word) : MachineData :=
  { d with status := flags x y }

private theorem cmp_first :
    cpu ⟨d, p⟩ (wide (.SUBS_s zero (reg a) (rhs b))) =
      .ok ⟨compare d (val d a) (val d b), p + 4⟩ := by
  change @Except.ok String MachineState ⟨compare d ((val d a).take 64)
    ((val d b).take 64 <<< (0 : Nat)), p + 4⟩ = _
  simp [BitVec.take]

theorem branch (t : Test) (dest : Int64) :
    execute ⟨d, p⟩ (lower (.branch t a b dest)) =
      .ok ⟨compare d (val d a) (val d b),
        if t.holds (val d a) (val d b) then dest else p + 8⟩ := by
  simp only [execute, lower, cmp_first, bind, Except.bind]
  let c := compare d (val d a) (val d b)
  change Kraken.Effects.run 0 (.require_exec_access ⟨p + 4, p + 4 + 4⟩ (fun _ =>
    if (cond t).interp (flags (val d a) (val d b)) then
      .done ⟨c, dest + 0⟩ else .done ⟨c, p + 4 + 4⟩)) = _
  rw [condition, next, Int64.add_zero]
  split <;> rfl

private theorem mask_first :
    cpu ⟨d, p⟩ (addressOf a) = .ok ⟨address d (val d a), p + 4⟩ := by
  change @Except.ok String MachineState ⟨address d ((val d a).take 64), p + 4⟩ = _
  simp [BitVec.take]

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

theorem load (v : UInt8) (valid : Mem.loadBytes d.dmem (mask (val d a)) 1 = some [v]) :
    execute ⟨d, p⟩ (lower (.load r a)) =
      .ok ⟨assign (address d (val d a)) r (widen v), p + 8⟩ := by
  simp only [execute, lower, mask_first, bind, Except.bind]
  let t := address d (val d a)
  change Kraken.Effects.run 0 (.require_exec_access ⟨p + 4, p + 4 + 4⟩ (fun _ =>
    t.load (BitVec.ofInt 64 (((mask (val d a)).take 64).signed + (0 : Int64).toInt)) .W8
      (fun x u => .done ⟨assign u r ((x.zeroExtend 32).zeroExtend 64), p + 4 + 4⟩))) = _
  rw [next, Kraken.Effects.run]
  simp only [BitVec.take, BitVec.extractLsb'_eq_self, BitVec.signed,
    show (0 : Int64).toInt = 0 from rfl, Int.add_zero, BitVec.ofInt_toInt]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [valid]
  dsimp only
  split <;> rw [load_byte] <;> rfl

theorem store (old : UInt8) (valid : Mem.loadBytes d.dmem (mask (val d a)) 1 = some [old]) :
    execute ⟨d, p⟩ (lower (.store r a)) =
      .ok ⟨transfer (address d (val d a)) (val d a) (byte (val d r)), p + 8⟩ := by
  simp only [execute, lower, mask_first, bind, Except.bind]
  let t := address d (val d a)
  change Kraken.Effects.run 0 (.require_exec_access ⟨p + 4, p + 4 + 4⟩ (fun _ =>
    t.store (BitVec.ofInt 64 (((mask (val d a)).take 64).signed + (0 : Int64).toInt))
      (w := .W8) (((val t r).take 32).take 8) (fun u => .done ⟨u, p + 4 + 4⟩))) = _
  have same : val t r = val d r := by cases r <;> rfl
  rw [next, Kraken.Effects.run, same]
  have take (x : Word) : x.take 64 = x := by simp [BitVec.take]
  simp only [take, BitVec.signed, show (0 : Int64).toInt = 0 from rfl,
    Int.add_zero, BitVec.ofInt_toInt]
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  rw [show Kraken.AArch64.MemWidth.W8.bytes = 1 from rfl, low_byte]
  erw [valid]
  dsimp only
  split <;> rfl

end GWBasic.Session.Engine.Machine
