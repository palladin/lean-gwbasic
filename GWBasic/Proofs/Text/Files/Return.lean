import GWBasic.Proofs.Text.Files.Checks

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

private def address (i : Nat) := i.toUInt64.toBitVec.take 64

def comparePointers (i j : Nat) :=
  StatusFlags.subs (address i - (address j <<< (0 : Nat))) (address i) (address j <<< (0 : Nat))

private theorem address_nat {n : Nat} (h : n ≤ capacity) : (address n).toNat = n := by
  unfold capacity at h
  simp only [address, BitVec.take, BitVec.extractLsb'_eq_self]
  change n % 2^64 = n
  omega

theorem emptyName (hi : i ≤ capacity) (hj : j ≤ capacity) :
    run line (gas+2) 4420 i j k verb b f =
      run line gas (if i = j then 4452 else 4428) i j k verb b (comparePointers i j) := by
  refine Eq.trans (b := run line (gas+1) 4424 i j k verb b (comparePointers i j)) ?_ ?_
  · parser_step; rfl
  · parser_step
    have z : (comparePointers i j).z = true ↔ i = j := by
      change ((address i - (address j <<< (0 : Nat))) == 0#64) = true ↔ _
      rw [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add, ← BitVec.toNat_inj, address_nat hi]
      simp [address_nat hj]
    have eq : (if (comparePointers i j).z then (4452 : Int64) else 4428) =
        if i = j then 4452 else 4428 := by simp only [z]
    rw [← eq]
    exact jump (data line i j k verb b (comparePointers i j)) ⟨4424,4428⟩ 4452 4428 _

theorem recognized : run line (gas+1) 4428 i j k verb b f =
    run line gas 4432 i j k verb b f verb := by
  parser_step
  have eq : data line i j k verb b f verb =
      { data line i j k verb b f with regs.X0 := verb.toUInt64 } := rfl
  conv => rhs; rw [eq, ← move32]
  rfl

file_skip recognizedRet 4432 4464

macro "file_result " name:ident addr:num next:num code:num : command =>
  `(theorem $name {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags} :
      run line (gas+1) $addr i j k verb b f =
        run line gas $next i j k verb b f $code := by
    parser_step
    have eq : data line i j k verb b f $code =
        { data line i j k verb b f with regs.X0 := immediate $code } := by rfl
    conv => rhs; rw [eq]
    rfl)

file_result ordinaryResult 4436 4440 0
file_skip ordinaryRet 4440 4464
file_result missingResult 4444 4448 3
file_skip missingRet 4448 4464
file_result emptyResult 4452 4456 4
file_skip emptyRet 4456 4464
file_result syntaxResult 4460 4464 5

theorem ret {out : UInt8} : run line (gas+1) 4464 i j k verb b f out =
    run line gas 0 i j k verb b f out := by
  parser_step
  rfl

theorem finished {out : UInt8} : run line (gas+1) 0 i j k verb b f out =
    finish line ⟨data line i j k verb b f out,0⟩ := by
  rfl

end GWBasic.Proofs.Text.Files.Parser
