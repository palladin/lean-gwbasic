import GWBasic.Proofs.Interactive.Conversion.Storage
import GWBasic.Proofs.Interactive.Message
import GWBasic.Proofs.Text.Warning
import GWBasic.Proofs.Text.Tests
import GWBasic.Proofs.Interactive.Packed.Round

/-! The exit contract of an arithmetic reduction. Only overflow can write to the terminal. -/

namespace GWBasic.Proofs.Interactive.Entry.Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add Packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

abbrev regs : List XReg :=
  [.X0,.X3,.X5,.X7,.X8,.X14,.X15,.X16,.X17,.X19,.X20,.X21,.X22,.X23,.X27,.X30]

def Valid (p : Precision) (x : Magnitude) :=
  x = ⟨0,0⟩ ∨ Normal p x.m ∧ 0 < x.e ∧ x.e ≤ 382

theorem expNat {e : Int} (lo : 0 ≤ e) (hi : e ≤ 383) :
    (BitVec.ofInt 64 e).toNat = e.toNat := by
  conv => lhs; rw [← Int.toNat_of_nonneg lo, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem eqZero {w : Word} : w = 0 ↔ w.toNat = 0 := by
  rw [← BitVec.toNat_inj]; rfl

theorem mod_msub (a b : Word) :
    (a - a / b * b).toNat = a.toNat % b.toNat := by
  have bound := a.isLt
  have div := Nat.div_add_mod a.toNat b.toNat
  rw [Nat.mul_comm] at div
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mod_eq_of_lt (a := a.toNat / b.toNat * b.toNat) (by omega)]
  omega

theorem notSign (b : Bool) : (1 : Word) - signWord b = signWord (!b) := by cases b <;> rfl

abbrev RunTrace := Scan.Outcome

end GWBasic.Proofs.Interactive.Entry.Arithmetic

namespace GWBasic.Proofs.Interactive.Entry

namespace Scan.Extended.Arithmetic
abbrev RunTrace := Scan.Extended.Outcome
export GWBasic.Proofs.Interactive.Entry.Arithmetic (regs Valid expNat eqZero mod_msub notSign)
end Scan.Extended.Arithmetic

open Lean Elab Tactic in
elab "arithmetic_bytes" : tactic => do
  if (`GWBasic.Proofs.Interactive.Entry.Scan.Extended).isPrefixOf (← getCurrNamespace) then
    evalTactic (← `(tactic| emit_scan_bytes))
  else
    evalTactic (← `(tactic| emit_bytes))

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Spec (Value)
open_packed

variable {s t : CPU.State} {n : Nat}

inductive Done (s : CPU.State) (run : RunTrace) (budget : Nat) : Value × Bool → Prop where
  | ok {g t v} (lo : budget ≤ g) (fr : Frame s t regs) (val : Holds t v)
      (step : run = exec g pc%L.atomReady t) : Done s run budget (v, false)
  | warning {g t v} (lo : budget ≤ g) (fr : Frame s t (.X13 :: regs)) (col : t.get .X13 = 0)
      (val : Holds t v) (step : run = Spec.emit "Overflow\r\n" (exec g pc%L.atomReady t)) :
      Done s run budget (v, true)

theorem Done.before {run answer rs} (h : Done t run n answer)
    (fr : Frame s t rs) (sub : rs ⊆ regs := by decide) : Done s run n answer := by
  cases h with
  | ok lo ft val step => exact .ok lo ((fr.weaken sub).trans ft) val step
  | warning lo ft col val step =>
    exact .warning lo (((fr.weaken sub).weaken (by decide)).trans ft) col val step

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
