import GWBasic.Proofs.Interactive.Addition.Result
import GWBasic.Proofs.Interactive.Conversion.Convert

/-! Representation of the saved right operand and infix operators. -/

namespace GWBasic.Proofs.Interactive.Entry.Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add Packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

def byte : BinaryOp → UInt8
  | .plus => 43
  | .minus => 45
  | .times => 42

def opWord (op : BinaryOp) := CPU.widen (byte op)

theorem isMinus {op : BinaryOp} : opWord op = 45#64 ↔ op = .minus := by
  cases op <;> decide

theorem isTimes {op : BinaryOp} : opWord op = 42#64 ↔ op = .times := by
  cases op <;> decide

def significand : Value → Nat
  | .integer z => z.toInt.natAbs
  | v => (magnitude v).m

structure Other (s : CPU.State) (v : Value) : Prop where
  sign : s.get .X3 = signWord v.negative
  code : s.get .X5 = width v.kind
  expo : v.kind ≠ .integer → s.get .X7 = .ofInt 64 (magnitude v).e
  man : (s.get .X16).toNat = significand v

theorem Other.frame {v : Value} {rs} (h : Other s v) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X3,.X5,.X7,.X16], r ∉ rs := by decide) : Other t v := by
  refine ⟨(fr.reg _ (keep _ (by decide))).trans h.sign, (fr.reg _ (keep _ (by decide))).trans h.code,
    fun ne => (fr.reg _ (keep _ (by decide))).trans (h.expo ne), ?_⟩
  rw [fr.reg _ (keep _ (by decide))]
  exact h.man

end GWBasic.Proofs.Interactive.Entry.Arithmetic

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Arithmetic
export GWBasic.Proofs.Interactive.Entry.Arithmetic (byte opWord isMinus isTimes significand Other)
end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Arithmetic
