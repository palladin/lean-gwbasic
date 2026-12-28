import GWBasic.Proofs.Interactive.Conversion.Storage

/-! The two calls in convertValue have distinct responsibilities.
convert can leave an out-of-range magnitude or a carry. checkValue
rejects integer overflow. The caller handles a floating carry. -/

namespace GWBasic.Proofs.Interactive.Entry.Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open Packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

abbrev regs : List XReg := [.X0,.X14,.X15,.X17,.X19,.X20,.X21,.X22,.X23]

def limit (s : CPU.State) : Word := 32768 + s.get .X23

structure Carry (s : CPU.State) (neg : Bool) : Prop where
  code : s.get .X15 = 4
  exponent : s.get .X14 = 256
  nonzero : s.get .X17 ≠ 0
  sign : s.get .X23 = signWord neg

inductive Stage (s : CPU.State) : Evaluation Value → Prop where
  | ordinary {v : Value} (h : Holds s v) : Stage s (.ok v)
  | invalid (int : s.get .X15 = 2) (large : limit s ≤ s.get .X17) : Stage s (.error .overflow)
  | carry {neg : Bool} (c : Carry s neg) : Stage s (.overflow (.ok (largest .single neg)))

inductive Checked (s : CPU.State) : Evaluation Value → Prop where
  | ordinary {v : Value} (h : Holds s v) (fit : s.get .X14 < 256) : Checked s (.ok v)
  | carry {neg : Bool} (c : Carry s neg) : Checked s (.overflow (.ok (largest .single neg)))

abbrev valueRegs : List XReg := [.X23,.X15,.X14,.X17]

theorem Carry.frame (h : Carry s neg) (fr : Frame s t rs)
    (keep : ∀ r ∈ valueRegs, r ∉ rs := by decide) : Carry t neg :=
  ⟨(fr.reg _ (keep _ (by decide))).trans h.code, (fr.reg _ (keep _ (by decide))).trans h.exponent,
    by rw [fr.reg _ (keep _ (by decide))]; exact h.nonzero, (fr.reg _ (keep _ (by decide))).trans h.sign⟩

theorem Stage.frame {r} (h : Stage s r) (fr : Frame s t rs)
    (keep : ∀ q ∈ valueRegs, q ∉ rs := by decide) : Stage t r := by
  cases h with
  | ordinary val => exact .ordinary (val.frame fr keep)
  | carry c => exact .carry (c.frame fr keep)
  | invalid code large =>
    exact .invalid ((fr.reg _ (keep _ (by decide))).trans code)
      (by rw [limit, fr.reg _ (keep _ (by decide)), fr.reg _ (keep _ (by decide))]; exact large)

theorem integer_small {z : Int16} (h : Holds s (.integer z)) : ¬limit s ≤ s.get .X17 := by
  have pos := z.le_toInt
  have neg := z.toInt_lt
  rw [limit, h.1, BitVec.le_def, h.2.2]
  simp [Value.negative, Int16.lt_iff_toInt_lt, signWord]
  split <;> simp <;> omega

theorem sign_zero {bits : Nat} (h : (unpack p bits).m = 0) : sign p bits = false := by
  rw [unpack] at h
  by_cases zero : bits / 2^p.width = 0
  · simp [sign, zero]
  · have := Nat.pow_pos (n := p.width-1) (by decide : 0 < 2)
    simp [zero] at h
    omega

theorem zero_sign (h : Holds s v) (zero : s.get .X17 = 0) : s.get .X23 = 0 := by
  rw [h.1]
  have mag := h.2
  cases v with
  | integer z =>
    have val := mag.2
    rw [zero] at val
    have eq : z.toInt = 0 := by change 0 = _ at val; omega
    simp [signWord, Value.negative, Int16.lt_iff_toInt_lt, eq]
  | single f | double f =>
    have eq := (Number.mantissa mag).symm
    rw [zero] at eq
    rw [Value.negative, sign_zero eq]
    rfl

theorem float_exponent (h : Holds s v) (floating : s.get .X15 ≠ 2) : s.get .X14 < 256 := by
  have float {p : Precision} {bits : Nat} (regs : Number p (unpack p bits) s)
      (lt : bits < 2^(p.width+8)) : s.get .X14 < 256 := by
    have ok := storable_unpack p bits lt
    have hi : (unpack p bits).e ≤ 255 := by
      rcases ok with eq | ⟨_,_,bound⟩
      · rw [eq]; decide
      · exact bound
    rw [BitVec.lt_def, regs.exponent, ← Int.toNat_of_nonneg ok.nonnegative, BitVec.ofInt_natCast,
      BitVec.toNat_ofNat]
    change _ < 256
    omega
  cases v with
  | integer => exact False.elim (floating h.2.1)
  | single f => exact float h.2 f.bits.toNat_lt
  | double f => exact float h.2 f.bits.toNat_lt

end GWBasic.Proofs.Interactive.Entry.Conversion
