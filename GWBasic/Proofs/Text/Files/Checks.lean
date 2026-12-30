import GWBasic.Proofs.Text.Files.Steps

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

/-- Check each comparison and branch pair by reducing the concrete
opcode and its immediate or label in the executable. -/
macro "file_cmp " name:ident addr:num branch:num yes:num no:num x:num how:ident : command =>
  `(theorem $name {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags} :
      run line (gas+2) $addr i j k verb b f =
        run line gas (if b = $x then $yes else $no) i j k verb b (flags b $x) := by
    refine Eq.trans (b := run line (gas+1) $branch i j k verb b (flags b $x)) ?_ ?_
    · parser_step; rfl
    · parser_step; exact $how line i j k verb b b $x $branch $yes $no)

macro "file_fold " name:ident addr:num next:num : command =>
  `(theorem $name {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags} :
      run line (gas+1) $addr i j k verb b f =
        run line gas $next i j k verb (lower b) f := by
    parser_step
    have eq : data line i j k verb (lower b) f =
        { data line i j k verb b f with regs.X4 := (lower b).toUInt64 } := rfl
    rw [eq, ← fold]
    rfl)

macro "file_read " name:ident addr:num next:num off:num : command =>
  `(theorem $name {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}
      (ok : LineOK line) (fits : i + $off ≤ line.length) :
      run line (gas+1) $addr i j k verb b f =
        run line gas $next i j k verb (line[i+$off]?.getD 0) f := by
    parser_step
    exact atByte line i j k verb b f i $off ⟨$addr,$next⟩ $next ok fits)

macro "file_skip " name:ident addr:num dst:num : command =>
  `(theorem $name {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}
      {out : UInt8} :
      run line (gas+1) $addr i j k verb b f out =
        run line gas $dst i j k verb b f out := by
    parser_step; rfl)

private theorem zero (line : List UInt8) (i j k : Nat) (verb b : UInt8) (f : StatusFlags)
    (pc yes no : Int64) :
    let d := data line i j k verb b f
    Kraken.Effects.run 0 (.require_exec_access ⟨pc,no⟩ (fun _ =>
      if word b == 0#32 then .done ⟨d,yes⟩ else .done ⟨d,no⟩)) =
      .ok ⟨d, if b = 0 then yes else no⟩ := by
  dsimp only
  have eq : (if word b == 0#32 then yes else no) = if b = 0 then yes else no := by
    simp only [is_zero]
  rw [← eq]
  exact jump _ _ _ _ _

macro "file_cbz " name:ident addr:num yes:num no:num : command =>
  `(theorem $name {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags} :
      run line (gas+1) $addr i j k verb b f =
        run line gas (if b = 0 then $yes else $no) i j k verb b f := by
    parser_step; exact zero line i j k verb b f $addr $yes $no)

file_skip skip_leading 4116 4100
file_cmp isL 4124 4128 4184 4132 108 testEQ
file_cmp isS 4132 4136 4140 4436 115 testNE
file_read saveA 4140 4144 1
file_fold foldA 4144 4148
file_cmp isA 4148 4152 4156 4436 97 testNE
file_cbz missing 4272 4444 4276

end GWBasic.Proofs.Text.Files.Parser
