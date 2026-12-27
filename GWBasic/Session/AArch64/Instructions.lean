import Std.Tactic.BVDecide
import GWBasic.Session.AArch64.Invariant

/-! Individual steps of the assembled editor. Each PC and branch target
is reduced against Kraken's executable, including both device calls. -/

namespace GWBasic.Session.AArch64.Instr

set_option maxRecDepth 4096

open Kraken.AArch64 (MachineData)

def setX0 (d : MachineData) (x : UInt64) := { d with regs.X0 := x }
def setPtr (d : MachineData) (p : UInt64) := { d with regs.X19 := p }
def link (d : MachineData) (pc : Int64) := { d with regs.X30 := pc.toUInt64 }
def cmp (d : MachineData) (x y : UInt64) : MachineData :=
  { d with status := Kraken.AArch64.StatusFlags.subs (x.toBitVec - y.toBitVec) x.toBitVec y.toBitVec }
def store (d : MachineData) := { d with
  dmem := Mem.storeBytes d.dmem d.regs.X19.toBitVec [d.regs.X0.toUInt8] }

theorem cmp_z (d : MachineData) (x y : UInt64) :
    (cmp d x y).status.z = true ↔ x = y := by
  change (x.toBitVec - y.toBitVec == 0#64) = true ↔ x = y
  rw [← UInt64.toBitVec_inj]
  bv_decide

local macro "fetch" : tactic => `(tactic|
  (unfold cpu Kraken.AArch64.Executable.step Kraken.Executable.directivesAtAddress
     Kraken.Executable.labels
   rw [Kraken.Executable.withAddresses_eq_mapIdx]))

private theorem beq (d : MachineData) (p : Std.Rco Int64) (yes no : Int64) :
    Kraken.Effects.run 0 (.require_exec_access p (fun _ =>
      if d.status.z then .done ⟨d, yes⟩ else .done ⟨d, no⟩)) =
      .ok ⟨d, if d.status.z then yes else no⟩ := by
  split <;> rfl

private theorem take64 (x : UInt64) : x.toBitVec.take 64 = x.toBitVec := by
  simp [BitVec.take]

/-- MOV immediates here assemble to MOVZ with a zero shift. -/
private def imm (v : Int64) :=
  UInt64.ofBitVec (((BitVec.ofInt 64 v.toInt) &&& 65535#64) <<< (0 : Nat))

local macro "move_imm " v:num : tactic => `(tactic|
  (fetch
   rw [← show imm $v = $v from rfl]
   rfl))

variable (d : MachineData)

theorem reset : cpu ⟨d, 0x400⟩ = .ok ⟨setPtr d 0x600, 0x404⟩ := by move_imm 0x600
theorem letterO : cpu ⟨d, 0x404⟩ = .ok ⟨setX0 d 79, 0x408⟩ := by move_imm 79
theorem echoO : cpu ⟨d, 0x408⟩ = .ok ⟨link d 0x40c, 0x49c⟩ := by fetch; rfl
theorem letterK : cpu ⟨d, 0x40c⟩ = .ok ⟨setX0 d 107, 0x410⟩ := by move_imm 107
theorem echoK : cpu ⟨d, 0x410⟩ = .ok ⟨link d 0x414, 0x49c⟩ := by fetch; rfl
theorem promptCR : cpu ⟨d, 0x414⟩ = .ok ⟨setX0 d 13, 0x418⟩ := by move_imm 13
theorem echoCR : cpu ⟨d, 0x418⟩ = .ok ⟨link d 0x41c, 0x49c⟩ := by fetch; rfl
theorem promptLF : cpu ⟨d, 0x41c⟩ = .ok ⟨setX0 d 10, 0x420⟩ := by move_imm 10
theorem echoLF : cpu ⟨d, 0x420⟩ = .ok ⟨link d 0x424, 0x49c⟩ := by fetch; rfl
theorem readKey : cpu ⟨d, 0x424⟩ = .ok ⟨link d 0x428, 0x498⟩ := by fetch; rfl

theorem cmpEOF : cpu ⟨d, 0x428⟩ = .ok ⟨cmp d d.regs.X0 256, 0x42c⟩ := by
  fetch; unfold cmp; rw [← take64 d.regs.X0]; rfl

theorem ifEOF : cpu ⟨d, 0x42c⟩ = .ok ⟨d, if d.status.z then 0x4a0 else 0x430⟩ := by
  fetch; exact beq d _ _ _

theorem cmpEnter : cpu ⟨d, 0x430⟩ = .ok ⟨cmp d d.regs.X0 13, 0x434⟩ := by
  fetch; unfold cmp; rw [← take64 d.regs.X0]; rfl

theorem ifEnter : cpu ⟨d, 0x434⟩ = .ok ⟨d, if d.status.z then 0x488 else 0x438⟩ := by
  fetch; exact beq d _ _ _

theorem cmpBS : cpu ⟨d, 0x438⟩ = .ok ⟨cmp d d.regs.X0 8, 0x43c⟩ := by
  fetch; unfold cmp; rw [← take64 d.regs.X0]; rfl

theorem ifBS : cpu ⟨d, 0x43c⟩ = .ok ⟨d, if d.status.z then 0x464 else 0x440⟩ := by
  fetch; exact beq d _ _ _

theorem cmpFull : cpu ⟨d, 0x440⟩ = .ok ⟨cmp d d.regs.X19 0x6ff, 0x444⟩ := by
  fetch; unfold cmp; rw [← take64 d.regs.X19]; rfl

theorem ifFull : cpu ⟨d, 0x444⟩ = .ok ⟨d, if d.status.z then 0x458 else 0x448⟩ := by
  fetch; exact beq d _ _ _

private theorem low_byte (v : UInt64) :
    ((v.toBitVec.take 32).take 8).toBytes 1 = [v.toUInt8] := by
  have cut : ((v.toBitVec.take 32).take 8) = v.toUInt8.toBitVec := by
    simp [BitVec.take, UInt64.toBitVec_toUInt8, BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64)]
  rw [cut]
  exact (by decide +kernel : ∀ b : UInt8, b.toBitVec.toBytes 1 = [b]) _

theorem write (old : UInt8) (valid : Mem.loadBytes d.dmem d.regs.X19.toBitVec 1 = some [old]) :
    cpu ⟨d, 0x448⟩ = .ok ⟨store d, 0x44c⟩ := by
  fetch
  change Kraken.Effects.run 0 (.require_exec_access _ (fun _ =>
    d.store (BitVec.ofInt 64 ((d.regs.X19.toBitVec.take 64).signed + (0 : Int64).toInt))
      (w := .W8) ((d.regs.X0.toBitVec.take 32).take 8) (fun s => .done ⟨s, 0x44c⟩))) = _
  rw [Kraken.Effects.run]
  simp only [take64, BitVec.signed, show (0 : Int64).toInt = 0 from rfl, Int.add_zero,
    BitVec.ofInt_toInt]
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  rw [show Kraken.AArch64.MemWidth.W8.bytes = 1 from rfl, low_byte]
  erw [valid]
  dsimp only
  split <;> rfl

theorem inc : cpu ⟨d, 0x44c⟩ = .ok ⟨setPtr d (d.regs.X19 + 1), 0x450⟩ := by
  fetch
  have eq : d.regs.X19 + 1 = UInt64.ofBitVec (d.regs.X19.toBitVec.take 64 + 1#64) := by
    simp [BitVec.take, UInt64.ofBitVec_add]
  rw [eq]; rfl

theorem echoText : cpu ⟨d, 0x450⟩ = .ok ⟨link d 0x454, 0x49c⟩ := by fetch; rfl
theorem textDone : cpu ⟨d, 0x454⟩ = .ok ⟨d, 0x424⟩ := by fetch; rfl
theorem bell : cpu ⟨d, 0x458⟩ = .ok ⟨setX0 d 7, 0x45c⟩ := by move_imm 7
theorem echoBell : cpu ⟨d, 0x45c⟩ = .ok ⟨link d 0x460, 0x49c⟩ := by fetch; rfl
theorem fullDone : cpu ⟨d, 0x460⟩ = .ok ⟨d, 0x424⟩ := by fetch; rfl

theorem cmpEmpty : cpu ⟨d, 0x464⟩ = .ok ⟨cmp d d.regs.X19 0x600, 0x468⟩ := by
  fetch; unfold cmp; rw [← take64 d.regs.X19]; rfl

theorem ifEmpty : cpu ⟨d, 0x468⟩ = .ok ⟨d, if d.status.z then 0x424 else 0x46c⟩ := by
  fetch; exact beq d _ _ _

theorem dec : cpu ⟨d, 0x46c⟩ = .ok ⟨setPtr d (d.regs.X19 - 1), 0x470⟩ := by
  fetch
  have eq : d.regs.X19 - 1 = UInt64.ofBitVec (d.regs.X19.toBitVec.take 64 - 1#64) := by
    simp [BitVec.take, UInt64.ofBitVec_sub]
  rw [eq]; rfl

theorem eraseBS : cpu ⟨d, 0x470⟩ = .ok ⟨link d 0x474, 0x49c⟩ := by fetch; rfl
theorem space : cpu ⟨d, 0x474⟩ = .ok ⟨setX0 d 32, 0x478⟩ := by move_imm 32
theorem eraseSpace : cpu ⟨d, 0x478⟩ = .ok ⟨link d 0x47c, 0x49c⟩ := by fetch; rfl
theorem bs : cpu ⟨d, 0x47c⟩ = .ok ⟨setX0 d 8, 0x480⟩ := by move_imm 8
theorem eraseDoneBS : cpu ⟨d, 0x480⟩ = .ok ⟨link d 0x484, 0x49c⟩ := by fetch; rfl
theorem eraseDone : cpu ⟨d, 0x484⟩ = .ok ⟨d, 0x424⟩ := by fetch; rfl
theorem enterCR : cpu ⟨d, 0x488⟩ = .ok ⟨link d 0x48c, 0x49c⟩ := by fetch; rfl
theorem lf : cpu ⟨d, 0x48c⟩ = .ok ⟨setX0 d 10, 0x490⟩ := by move_imm 10
theorem enterLF : cpu ⟨d, 0x490⟩ = .ok ⟨link d 0x494, 0x49c⟩ := by fetch; rfl
theorem enterDone : cpu ⟨d, 0x494⟩ = .ok ⟨d, 0x4a4⟩ := by fetch; rfl

theorem readReturn (key : Key) :
    cpu (answer ⟨link d 0x428, 0x498⟩ key) = .ok ⟨link (setX0 d (keyCode key)) 0x428, 0x428⟩ := by
  fetch; rfl

theorem putReturn (pc : Int64) : cpu ⟨link d pc, 0x49c⟩ = .ok ⟨link d pc, pc⟩ := by
  fetch
  change Kraken.Effects.run 0 (.require_exec_access _ (fun _ =>
    .done ⟨link d pc, Int64.ofInt (pc.toUInt64.toBitVec.take 64).signed⟩)) = _
  rw [Kraken.Effects.run]
  simp [BitVec.take, BitVec.signed]
  rfl

/-! Boot, command dispatch and the shared byte reader. -/

def setScan (d : MachineData) (x : UInt64) := { d with regs.X20 := x }

private theorem bne (d : MachineData) (p : Std.Rco Int64) (yes no : Int64) :
    Kraken.Effects.run 0 (.require_exec_access p (fun _ =>
      if !d.status.z then .done ⟨d, no⟩ else .done ⟨d, yes⟩)) =
      .ok ⟨d, if d.status.z then yes else no⟩ := by
  cases d.status.z <;> rfl

local macro "cmp_input" : tactic => `(tactic|
  (fetch; unfold cmp; rw [← take64 d.regs.X0]; rfl))

local macro "fold_ascii" : tactic => `(tactic|
  (fetch
   rw [show d.regs.X0 ||| 32 = UInt64.ofBitVec (d.regs.X0.toBitVec.take 64 ||| 32#64)
     by simp [BitVec.take, UInt64.ofBitVec_or]]
   rfl))

theorem startClear : cpu ⟨d, 0x3e8⟩ = .ok ⟨link d 0x3ec, 0x558⟩ := by fetch; rfl
theorem bannerRead : cpu ⟨d, 0x3ec⟩ = .ok ⟨link d 0x3f0, 0x53c⟩ := by fetch; rfl
theorem bannerCmp : cpu ⟨d, 0x3f0⟩ = .ok ⟨cmp d d.regs.X0 256, 0x3f4⟩ := by cmp_input
theorem bannerEnd : cpu ⟨d, 0x3f4⟩ = .ok ⟨d, if d.status.z then 0x400 else 0x3f8⟩ := by
  fetch; exact beq d _ _ _
theorem bannerEmit : cpu ⟨d, 0x3f8⟩ = .ok ⟨link d 0x3fc, 0x49c⟩ := by fetch; rfl
theorem bannerNext : cpu ⟨d, 0x3fc⟩ = .ok ⟨d, 0x3ec⟩ := by fetch; rfl

theorem dispatch : cpu ⟨d, 0x4a4⟩ = .ok ⟨setScan d 0x600, 0x4a8⟩ := by move_imm 0x600
theorem leadRead : cpu ⟨d, 0x4a8⟩ = .ok ⟨link d 0x4ac, 0x53c⟩ := by fetch; rfl
theorem leadCmp : cpu ⟨d, 0x4ac⟩ = .ok ⟨cmp d d.regs.X0 32, 0x4b0⟩ := by cmp_input
theorem leadSpace : cpu ⟨d, 0x4b0⟩ = .ok ⟨d, if d.status.z then 0x4a8 else 0x4b4⟩ := by
  fetch; exact beq d _ _ _
theorem foldC : cpu ⟨d, 0x4b4⟩ = .ok ⟨setX0 d (d.regs.X0 ||| 32), 0x4b8⟩ := by fold_ascii
theorem cmpC : cpu ⟨d, 0x4b8⟩ = .ok ⟨cmp d d.regs.X0 99, 0x4bc⟩ := by cmp_input
theorem ifC : cpu ⟨d, 0x4bc⟩ = .ok ⟨d, if d.status.z then 0x4c0 else 0x400⟩ := by
  fetch; exact bne d _ _ _
theorem readL : cpu ⟨d, 0x4c0⟩ = .ok ⟨link d 0x4c4, 0x53c⟩ := by fetch; rfl
theorem foldL : cpu ⟨d, 0x4c4⟩ = .ok ⟨setX0 d (d.regs.X0 ||| 32), 0x4c8⟩ := by fold_ascii
theorem cmpL : cpu ⟨d, 0x4c8⟩ = .ok ⟨cmp d d.regs.X0 108, 0x4cc⟩ := by cmp_input
theorem ifL : cpu ⟨d, 0x4cc⟩ = .ok ⟨d, if d.status.z then 0x4d0 else 0x400⟩ := by
  fetch; exact bne d _ _ _
theorem readS : cpu ⟨d, 0x4d0⟩ = .ok ⟨link d 0x4d4, 0x53c⟩ := by fetch; rfl
theorem foldS : cpu ⟨d, 0x4d4⟩ = .ok ⟨setX0 d (d.regs.X0 ||| 32), 0x4d8⟩ := by fold_ascii
theorem cmpS : cpu ⟨d, 0x4d8⟩ = .ok ⟨cmp d d.regs.X0 115, 0x4dc⟩ := by cmp_input
theorem ifS : cpu ⟨d, 0x4dc⟩ = .ok ⟨d, if d.status.z then 0x4e0 else 0x400⟩ := by
  fetch; exact bne d _ _ _
theorem endRead : cpu ⟨d, 0x4e0⟩ = .ok ⟨link d 0x4e4, 0x53c⟩ := by fetch; rfl
theorem endCmp : cpu ⟨d, 0x4e4⟩ = .ok ⟨cmp d d.regs.X0 256, 0x4e8⟩ := by cmp_input
theorem endClear : cpu ⟨d, 0x4e8⟩ = .ok ⟨d, if d.status.z then 0x534 else 0x4ec⟩ := by
  fetch; exact beq d _ _ _
theorem separatorCmp : cpu ⟨d, 0x4ec⟩ = .ok ⟨cmp d d.regs.X0 32, 0x4f0⟩ := by cmp_input
theorem separator : cpu ⟨d, 0x4f0⟩ = .ok ⟨d, if d.status.z then 0x4f4 else 0x400⟩ := by
  fetch; exact bne d _ _ _
theorem modeRead : cpu ⟨d, 0x4f4⟩ = .ok ⟨link d 0x4f8, 0x53c⟩ := by fetch; rfl
theorem modeCmp : cpu ⟨d, 0x4f8⟩ = .ok ⟨cmp d d.regs.X0 32, 0x4fc⟩ := by cmp_input
theorem modeSpace : cpu ⟨d, 0x4fc⟩ = .ok ⟨d, if d.status.z then 0x4f4 else 0x500⟩ := by
  fetch; exact beq d _ _ _
theorem modeEnd : cpu ⟨d, 0x500⟩ = .ok ⟨cmp d d.regs.X0 256, 0x504⟩ := by cmp_input
theorem modeClear : cpu ⟨d, 0x504⟩ = .ok ⟨d, if d.status.z then 0x534 else 0x508⟩ := by
  fetch; exact beq d _ _ _
theorem cmpZero : cpu ⟨d, 0x508⟩ = .ok ⟨cmp d d.regs.X0 48, 0x50c⟩ := by cmp_input
theorem ifZero : cpu ⟨d, 0x50c⟩ = .ok ⟨d, if d.status.z then 0x520 else 0x510⟩ := by
  fetch; exact beq d _ _ _
theorem cmpOne : cpu ⟨d, 0x510⟩ = .ok ⟨cmp d d.regs.X0 49, 0x514⟩ := by cmp_input
theorem ifOne : cpu ⟨d, 0x514⟩ = .ok ⟨d, if d.status.z then 0x400 else 0x518⟩ := by
  fetch; exact beq d _ _ _
theorem cmpTwo : cpu ⟨d, 0x518⟩ = .ok ⟨cmp d d.regs.X0 50, 0x51c⟩ := by cmp_input
theorem ifTwo : cpu ⟨d, 0x51c⟩ = .ok ⟨d, if d.status.z then 0x520 else 0x400⟩ := by
  fetch; exact bne d _ _ _
theorem trailRead : cpu ⟨d, 0x520⟩ = .ok ⟨link d 0x524, 0x53c⟩ := by fetch; rfl
theorem trailCmp : cpu ⟨d, 0x524⟩ = .ok ⟨cmp d d.regs.X0 32, 0x528⟩ := by cmp_input
theorem trailSpace : cpu ⟨d, 0x528⟩ = .ok ⟨d, if d.status.z then 0x520 else 0x52c⟩ := by
  fetch; exact beq d _ _ _
theorem trailEnd : cpu ⟨d, 0x52c⟩ = .ok ⟨cmp d d.regs.X0 256, 0x530⟩ := by cmp_input
theorem trailClear : cpu ⟨d, 0x530⟩ = .ok ⟨d, if d.status.z then 0x534 else 0x400⟩ := by
  fetch; exact bne d _ _ _
theorem callClear : cpu ⟨d, 0x534⟩ = .ok ⟨link d 0x538, 0x558⟩ := by fetch; rfl
theorem clearDone : cpu ⟨d, 0x538⟩ = .ok ⟨d, 0x400⟩ := by fetch; rfl

theorem scanCmp : cpu ⟨d, 0x53c⟩ = .ok ⟨cmp d d.regs.X20 d.regs.X19, 0x540⟩ := by
  fetch; unfold cmp
  rw [← take64 d.regs.X20, ← show d.regs.X19.toBitVec.take 64 <<< (0 : Nat) =
    d.regs.X19.toBitVec by simp [BitVec.take]]
  rfl

theorem atEnd : cpu ⟨d, 0x540⟩ = .ok ⟨d, if d.status.z then 0x550 else 0x544⟩ := by
  fetch; exact beq d _ _ _

private theorem load_byte (b : UInt8) :
    UInt64.ofBitVec (((BitVec.ofBytes 8 [b]).zeroExtend 32).zeroExtend 64) = b.toUInt64 := by
  revert b
  decide +kernel

theorem readByte (b : UInt8) (valid : Mem.loadBytes d.dmem d.regs.X20.toBitVec 1 = some [b]) :
    cpu ⟨d, 0x544⟩ = .ok ⟨setX0 d b.toUInt64, 0x548⟩ := by
  fetch
  change Kraken.Effects.run 0 (.require_exec_access _ (fun _ =>
    d.load (BitVec.ofInt 64 ((d.regs.X20.toBitVec.take 64).signed + (0 : Int64).toInt)) .W8
      (fun v s => .done ⟨setX0 s (.ofBitVec ((v.zeroExtend 32).zeroExtend 64)), 0x548⟩))) = _
  rw [Kraken.Effects.run]
  simp only [take64, BitVec.signed, show (0 : Int64).toInt = 0 from rfl, Int.add_zero,
    BitVec.ofInt_toInt]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [valid]
  dsimp only
  split <;> rw [← load_byte b] <;> rfl

theorem advanceScan : cpu ⟨d, 0x548⟩ = .ok ⟨setScan d (d.regs.X20 + 1), 0x54c⟩ := by
  fetch
  have eq : d.regs.X20 + 1 = UInt64.ofBitVec (d.regs.X20.toBitVec.take 64 + 1#64) := by
    simp [BitVec.take, UInt64.ofBitVec_add]
  rw [eq]; rfl

theorem scanReturn (pc : Int64) (h : d.regs.X30 = pc.toUInt64) :
    cpu ⟨d, 0x54c⟩ = .ok ⟨d, pc⟩ := by
  fetch
  change Kraken.Effects.run 0 (.require_exec_access _ (fun _ =>
    .done ⟨d, Int64.ofInt (d.regs.X30.toBitVec.take 64).signed⟩)) = _
  rw [Kraken.Effects.run, h]
  simp [BitVec.take, BitVec.signed]
  rfl

theorem sentinel : cpu ⟨d, 0x550⟩ = .ok ⟨setX0 d 256, 0x554⟩ := by move_imm 256
theorem endReturn : cpu ⟨d, 0x554⟩ = .ok ⟨d, 0x54c⟩ := by fetch; rfl

theorem clearReturn (pc : Int64) : cpu ⟨link d pc, 0x558⟩ = .ok ⟨link d pc, pc⟩ := by
  fetch
  change Kraken.Effects.run 0 (.require_exec_access _ (fun _ =>
    .done ⟨link d pc, Int64.ofInt (pc.toUInt64.toBitVec.take 64).signed⟩)) = _
  rw [Kraken.Effects.run]
  simp [BitVec.take, BitVec.signed]
  rfl

end GWBasic.Session.AArch64.Instr
