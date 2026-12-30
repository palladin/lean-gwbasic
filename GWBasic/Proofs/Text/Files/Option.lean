import GWBasic.Proofs.Text.Files.Checks

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

/-! The only valid option after the filename is SAVE's ASCII flag. -/

macro "file_tail " name:ident addr:num next:num : command =>
  `(theorem $name {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}
      (ok : LineOK line) (fits : k + 1 ≤ line.length) :
      run line (gas+2) $addr i j k verb b f =
        run line gas $next i j (k+1) verb (line[k+1]?.getD 0) f := by
    refine Eq.trans (b := run line (gas+1) ($addr+4) i j (k+1) verb b f) ?_ ?_
    · parser_step; unfold data; rw [← plus k 1]; rfl
    · parser_step
      exact atByte line i j (k+1) verb b f (k+1) 0 ⟨$addr+4,$next⟩ $next ok fits)

file_tail afterName 4336 4344
file_cmp tailBlank 4344 4348 4336 4352 32 testEQ
file_cbz tailEnd 4352 4420 4356

theorem isSave : run line (gas+2) 4356 i j k verb b f =
    run line gas (if verb = 2 then 4364 else 4460) i j k verb b (flags verb 2) := by
  refine Eq.trans (b := run line (gas+1) 4360 i j k verb b (flags verb 2)) ?_ ?_
  · parser_step; rfl
  · parser_step; exact testNE line i j k verb b verb 2 4360 4364 4460

file_cmp comma 4364 4368 4372 4460 44 testNE
file_tail afterComma 4372 4380
file_cmp optionBlank 4380 4384 4372 4388 32 testEQ
file_fold foldOption 4388 4392
file_cmp optionA 4392 4396 4400 4460 97 testNE
file_tail afterOption 4400 4408
file_cmp lastBlank 4408 4412 4400 4416 32 testEQ

theorem lastEnd : run line (gas+1) 4416 i j k verb b f =
    run line gas (if b = 0 then 4420 else 4460) i j k verb b f := by
  parser_step
  have eq : (if word b != 0#32 then (4460 : Int64) else 4420) = if b = 0 then 4420 else 4460 := by
    cases h : word b == 0#32 <;> simp [← is_zero, bne, h]
  rw [← eq]
  exact jump (data line i j k verb b f) ⟨4416,4420⟩ 4460 4420 (word b != 0#32)

end GWBasic.Proofs.Text.Files.Parser
