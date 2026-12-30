import GWBasic.Proofs.Text.Expression.Builtin.Val.Radix

/-! All 256 source bytes agree with the assembly digit tests for both supported bases. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code digit)
open Spec.Expression (valBlank)

variable {s t r : CPU.State} {pc dst : Int64} {gas cost need n j k p : Nat}
  {m u : MachineState} {rs : List XReg} {d e : MachineData} {i : Word}
  {v : Value} {x : String} {bs out tail : List UInt8} {b : UInt8} {neg : Bool}

open Spec.Parser (unsigned)
variable {base acc a : Nat}


verify_text L.valueRadix .. L.valueRadix_24
verify_text L.valueRadix_32 .. L.valueSkip
verify_text L.valueBased_4 .. L.basedValueDone_16

def letter (b : UInt8) : Word := (CPU.widen b ||| 32) - 97

def trial (b : UInt8) : Option Word :=
  if 10 ≤ CPU.widen b - 48 then
    if 6 ≤ letter b then none else some (letter b + 10)
  else some (CPU.widen b - 48)

def decimalDigit (base : Nat) (b : UInt8) : Option Nat := do
  let d ← trial b
  if d < BitVec.ofNat 64 base then some d.toNat else none

theorem digits_eq (valid : base = 8 ∨ base = 16) (b : UInt8) :
    decode base b = decimalDigit base b := by
  rcases valid with rfl|rfl <;> revert b <;> decide +kernel

abbrev testRegs : List XReg := [.X0,.X19]

def testPC (b : UInt8) : Int64 := if (trial b).isSome then textpc%L.valueAccumulate else textpc%L.basedValueDone

theorem test (byte : s.get .X0 = CPU.widen b) :
    ∃ t, Path 8 textpc%L.valueBased_4 s (testPC b) t ∧ Frame s t testRegs ∧
      ∀ a, trial b = some a → t.get .X19 = a := by
  have p := steps% L.valueBased_4 .. L.valueBased_12 from s
  simp only [compared_ge,get_put,ite_true,byte,Bool.not_eq_true',decide_eq_false_iff_not] at p
  by_cases num : 10 ≤ CPU.widen b - 48
  · rw [ite_eq_right (fun ne => ne num)] at p
    have q := extendStep (extendStep (extendStep (extendStep p (textstep%L.valueBased_16 _))
      (textstep%L.valueBased_20 _)) (textstep%L.valueBased_24 _)) (textstep%L.valueBased_28 _)
    simp only [compared_ge,get_put,get_compared,reduceCtorEq,ite_false,ite_true,byte,decide_eq_true_iff] at q
    rw [←show letter b = (CPU.widen b ||| 32) - 97 from rfl] at q
    by_cases high : 6 ≤ letter b
    · rw [ite_eq_left high] at q
      simp only [testPC,trial,ite_eq_left num,ite_eq_left high]
      refine ⟨_,q.extend (by decide),?_,?_⟩
      · keep_registers
      · intro a h;cases h
    · rw [ite_eq_right high] at q
      have z := extendStep q (textstep%L.valueBased_32 _)
      simp only [testPC,trial,ite_eq_left num,ite_eq_right high]
      refine ⟨_,z,?_,?_⟩
      · keep_registers
      · intro a h;cases h;simp [get_put,get_compared]
  · rw [ite_eq_left num] at p
    simp only [testPC,trial,ite_eq_right num]
    refine ⟨_,p.extend (by decide),?_,?_⟩
    · keep_registers
    · intro a h;cases h;simp [get_compared,get_put]

end GWBasic.Proofs.Text.Expression.Builtin.Val
