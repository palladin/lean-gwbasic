import GWBasic.Proofs.Text.Files.Arithmetic
import GWBasic.Proofs.Text.Files.Fetch

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

theorem entry : run line (gas+1) 4096 0 0 0 0 0 f =
    run line gas 4100 0 0 0 0 0 f := by
  parser_step
  have eq : data line 0 0 0 0 0 f =
      { data line 0 0 0 0 0 f with regs.X1 := (0 : Nat).toUInt64 } := rfl
  conv => rhs; rw [eq, ← move64]
  rfl

theorem testNE (line : List UInt8) (i j k : Nat) (verb b x y : UInt8)
    (pc yes no : Int64) :
    let d := data line i j k verb b (flags x y)
    Kraken.Effects.run 0 (.require_exec_access ⟨pc,yes⟩ (fun _ =>
      if !d.status.z then .done ⟨d,no⟩ else .done ⟨d,yes⟩)) =
      .ok ⟨d, if x = y then yes else no⟩ := by
  dsimp only
  have eq : (if (!(flags x y).z) then no else yes) = if x = y then yes else no := by
    cases h : (flags x y).z <;> simp [← same, h]
  rw [← eq]
  exact jump _ _ _ _ _

theorem testEQ (line : List UInt8) (i j k : Nat) (verb b x y : UInt8)
    (pc yes no : Int64) :
    let d := data line i j k verb b (flags x y)
    Kraken.Effects.run 0 (.require_exec_access ⟨pc,no⟩ (fun _ =>
      if d.status.z then .done ⟨d,yes⟩ else .done ⟨d,no⟩)) =
      .ok ⟨d, if x = y then yes else no⟩ := by
  dsimp only
  have eq : (if (flags x y).z then yes else no) = if x = y then yes else no := by
    simp only [same]
  rw [← eq]
  exact jump _ _ _ _ _

theorem leading_read (ok : LineOK line) (fits : i ≤ line.length) :
    run line (gas+1) 4100 i j k verb b f =
      run line gas 4104 i j k verb (line[i]?.getD 0) f := by
  parser_step
  exact atByte line i j k verb b f i 0 ⟨4100,4104⟩ 4104 ok fits

theorem leading_test : run line (gas+2) 4104 i j k verb b f =
    run line gas (if b = 32 then 4112 else 4120) i j k verb b (flags b 32) := by
  refine Eq.trans (b := run line (gas+1) 4108 i j k verb b (flags b 32)) ?_ ?_
  · parser_step; rfl
  · parser_step
    exact testNE line i j k verb b b 32 4108 4112 4120

theorem leading_next : run line (gas+1) 4112 i j k verb b f =
    run line gas 4116 (i+1) j k verb b f := by
  parser_step
  unfold data
  rw [← plus i 1]
  rfl

theorem fold_first : run line (gas+1) 4120 i j k verb b f =
    run line gas 4124 i j k verb (lower b) f := by
  parser_step
  have eq : data line i j k verb (lower b) f =
      { data line i j k verb b f with regs.X4 := (lower b).toUInt64 } := rfl
  rw [eq, ← fold]
  rfl

end GWBasic.Proofs.Text.Files.Parser
