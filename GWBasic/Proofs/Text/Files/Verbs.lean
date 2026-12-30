import GWBasic.Proofs.Text.Files.Checks

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

/-! The two verb prefixes end with the same test. X3 holds the return
tag and X5 the last letter to match. -/

file_read saveV 4156 4160 2
file_fold foldV 4160 4164
file_cmp isV 4164 4168 4172 4436 118 testNE
file_read loadO 4184 4188 1
file_fold foldO 4188 4192
file_cmp isO 4192 4196 4200 4436 111 testNE
file_read loadA 4200 4204 2
file_fold foldSecondA 4204 4208
file_cmp isSecondA 4208 4212 4216 4436 97 testNE

theorem expectE : run line (gas+1) 4176 i j k verb b f =
    run line gas 4180 i j 101 verb b f := by
  parser_step
  have eq : data line i j 101 verb b f =
      { data line i j k verb b f with regs.X5 := immediate 101 } := by rfl
  rw [eq]
  rfl
file_skip lastLetter 4180 4224

theorem markLoad : run line (gas+1) 4216 i j k verb b f =
    run line gas 4220 i j k 1 b f := by
  parser_step
  have eq : data line i j k 1 b f =
      { data line i j k verb b f with regs.X3 := immediate 1 } := by rfl
  rw [eq]
  rfl

file_read fourth 4224 4228 3
file_fold foldFourth 4228 4232

theorem matchLast {x : UInt8} (h : x = 100 ∨ x = 101) :
    run line (gas+2) 4232 i j x.toNat verb b f =
      run line gas (if b = x then 4240 else 4436) i j x.toNat verb b (flags b x) := by
  refine Eq.trans (b := run line (gas+1) 4236 i j x.toNat verb b (flags b x)) ?_ ?_
  · parser_step; rcases h with rfl | rfl <;> rfl
  · parser_step; exact testNE line i j x.toNat verb b b x 4236 4240 4436

theorem pastVerb : run line (gas+1) 4240 i j k verb b f =
    run line gas 4244 (i+4) j k verb b f := by
  parser_step
  unfold data
  rw [← plus i 4]
  rfl

end GWBasic.Proofs.Text.Files.Parser
