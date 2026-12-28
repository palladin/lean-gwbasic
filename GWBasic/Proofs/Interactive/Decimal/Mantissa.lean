import GWBasic.Proofs.Interactive.RadixDigit
import GWBasic.Proofs.Interactive.Decimal.Accumulate

/-! Digit loop invariants. Before the point, X3 advances only for
digits following the leading zeroes. After it, X6 counts trailing
zeroes that will be excluded when choosing the precision. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Decimal

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

/-- Before the decimal point there is no completed whole part. -/
abbrev Part := Option (List UInt8)

def raw (p : Part) (ds : List UInt8) := p.getD [] ++ ds
def strip (xs : List UInt8) := xs.dropWhile (· == 48)
def stage (p : Part) (ds : List UInt8) := strip (p.getD ds)
def count (p : Part) (ds : List UInt8) := (strip (raw p ds)).length
def places (p : Part) (ds : List UInt8) := if p.isSome then ds.length + 1 else 0
def significant (p : Part) (ds : List UInt8) :=
  count p (if p.isSome then (strip ds.reverse).reverse else ds)

variable {w : Spec.Workspace} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

theorem strip_snoc (ds : List UInt8) (b : UInt8) :
    strip (ds ++ [b]) = if (strip ds).length = 0 ∧ b = 48 then [] else strip ds ++ [b] := by
  unfold strip
  rw [List.dropWhile_append]
  cases ds.dropWhile (· == 48) <;> by_cases zero : b = 48 <;> simp [zero]

theorem count_snoc (p : Part) (ds : List UInt8) (b : UInt8) :
    count p (ds ++ [b]) =
      if count p ds = 0 ∧ b = 48 then 0 else count p ds + 1 := by
  unfold count raw
  rw [← List.append_assoc, strip_snoc]
  split <;> simp

theorem significant_snoc (p : Part) (ds : List UInt8) (b : UInt8) :
    significant p (ds ++ [b]) =
      if p.isSome ∧ b = 48 then significant p ds else count p (ds ++ [b]) := by
  cases p with
  | none => rfl
  | some whole =>
    by_cases zero : b = 48 <;> simp [significant, strip, zero]

theorem significant_le (p : Part) (ds : List UInt8) : significant p ds ≤ count p ds := by
  rw [← List.reverse_reverse ds]
  generalize ds.reverse = rev
  induction rev with
  | nil => cases p <;> exact Nat.le_refl _
  | cons b tail ih =>
    rw [List.reverse_cons]
    rw [significant_snoc, count_snoc]
    split <;> split <;> omega

theorem count_le (p : Part) (ds : List UInt8) : count p ds ≤ (raw p ds).length :=
  (List.dropWhile_sublist _).length_le

theorem plus_digit (p : Part) (ds : List UInt8) (d : digit b) :
    coefficient (chars (raw p (ds ++ [b]))) =
      coefficient (chars (raw p ds)) * 10 + (CPU.widen b - 48).toNat := by
  rw [BitVec.toNat_sub, Reader.wide]
  change _ = _ + (2^64 - 48 + b.toNat) % 2^64
  have eq : (2^64 - 48 + b.toNat) % 2^64 = b.toNat - 48 := by
    unfold digit at d
    omega
  rw [eq]
  simp [coefficient, chars, raw, List.foldl_append, Reader.char_code]

structure Registers (i : Nat) (out : List UInt8) (p : Part) (ds : List UInt8) (s : CPU.State) : Prop where
  start : s.get .X23 = .ofNat 64 (61440 + out.length)
  digits : s.get .X5 = .ofNat 64 (count p ds)
  zeros : s.get .X6 = .ofNat 64 (count p ds - significant p ds)
  point : s.get .X8 = .ofNat 64 (places p ds)
  value : Coefficient (s.get .X17) (s.get .X21) (coefficient (chars (raw p ds)))
  size : (raw p ds).length ≤ i

end GWBasic.Proofs.Interactive.Entry.Scan.Decimal
