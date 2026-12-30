import GWBasic.Proofs.Text.Files.Checks

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

/-! Crossing the boundary after a matched verb. With no space or
opening quote a longer identifier remains an ordinary BASIC command. -/

file_read boundaryRead 4244 4248 0
file_cmp boundarySpace 4248 4252 4256 4288 32 testNE

theorem skipBlank : run line (gas+1) 4256 i j k verb b f =
    run line gas 4260 (i+1) j k verb b f := by
  parser_step
  unfold data
  rw [← plus i 1]
  rfl

file_read blankRead 4260 4264 0
file_cmp moreBlanks 4264 4268 4256 4272 32 testEQ
file_cmp expectQuote 4276 4280 4284 4460 34 testNE
file_skip atQuote 4284 4300
file_cbz endVerb 4288 4444 4292
file_cmp prefixQuote 4292 4296 4300 4436 34 testNE

theorem enterQuote : run line (gas+1) 4300 i j k verb b f =
    run line gas 4304 (i+1) j k verb b f := by
  parser_step
  unfold data
  rw [← plus i 1]
  rfl

theorem initName : run line (gas+1) 4304 i j k verb b f =
    run line gas 4308 i i k verb b f := by
  parser_step
  have eq : data line i i k verb b f =
      { data line i j k verb b f with regs.X2 := i.toUInt64 } := rfl
  conv => rhs; rw [eq, ← move64 i]
  rfl

theorem nameRead (ok : LineOK line) (fits : j ≤ line.length) :
    run line (gas+1) 4308 i j k verb b f =
      run line gas 4312 i j k verb (line[j]?.getD 0) f := by
  parser_step
  exact atByte line i j k verb b f j 0 ⟨4308,4312⟩ 4312 ok fits

file_cbz endName 4312 4420 4316
file_cmp closeQuote 4316 4320 4332 4324 34 testEQ

theorem nextByte : run line (gas+1) 4324 i j k verb b f =
    run line gas 4328 i (j+1) k verb b f := by
  parser_step
  unfold data
  rw [← plus j 1]
  rfl

file_skip nextName 4328 4308

theorem initTail : run line (gas+1) 4332 i j k verb b f =
    run line gas 4336 i j j verb b f := by
  parser_step
  have eq : data line i j j verb b f =
      { data line i j k verb b f with regs.X5 := j.toUInt64 } := rfl
  conv => rhs; rw [eq, ← move64 j]
  rfl

end GWBasic.Proofs.Text.Files.Parser
