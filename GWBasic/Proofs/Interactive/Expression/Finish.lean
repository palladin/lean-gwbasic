import GWBasic.Proofs.Interactive.Expression.Accumulate

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Packed
open Spec (Value)
open Flow.Expression.Radix
open Flow.Expression.Radix renaming Base → DigitBase, decode → decodeByte

both_images_in Scan.Extended

namespace Flow.Expression.Radix

variable {m t : CPU.State} {n : Nat} {r : DigitBase} {ch : UInt8} {d : Nat}

verify_pc L.basedEnd .. L.finishBased

private theorem toInt (fit : n < 65536) :
    n.toInt16.toInt = if n < 32768 then (n : Int) else (n : Int) - 65536 := by
  have eq : n.toInt16.toUInt16.toNat = n := Nat.mod_eq_of_lt fit
  rw [int16, eq]

theorem positive (a : Acc r n m) (small : n < 32768) :
    Holds m (.integer n.toInt16) := by
  have conv := toInt (by omega : n < 65536)
  rw [ite_eq_left small] at conv
  refine ⟨?_, a.kind, ?_⟩
  · rw [a.sign]
    simp [Value.negative, signWord, Int16.lt_iff_toInt_lt, conv]
  · rw [a.value, conv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl

private theorem negative (a : Acc r n m) (fit : n < 65536) (high : 32768 ≤ n) (gas : Nat) :
    ∃ t, exec (gas+6) pc%L.basedEnd_12 m = exec gas pc%L.atomEnd t ∧
      Frame m t [.X17,.X20,.X23] ∧ Holds t (.integer n.toInt16) := by
  have conv := toInt fit
  rw [ite_eq_right (by omega)] at conv
  have neg : n.toInt16.toInt < 0 := by omega
  scan_pc L.basedEnd_12 .. L.finishBased
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · keep_registers
  · have sign : (Value.integer n.toInt16).negative = true := decide_eq_true (Int16.lt_iff_toInt_lt.mpr neg)
    rw [sign]; simp [get_put, a.sign, signWord]
  · simp [get_put, a.kind]
  · simp only [get_put, ite_true, ite_false, reduceCtorEq, BitVec.shiftLeft_zero,
      a.value, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, conv]
    change ((2^64 - (n % 2^64) + 65535) % 2^64 + 1) % 2^64 = _
    omega

theorem word (a : Acc r n m) (fit : n < 65536) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+9) pc%L.basedEnd m = exec g pc%L.atomEnd t ∧
      Frame m t [.X0,.X17,.X20,.X23] ∧ Holds t (.integer n.toInt16) := by
  let b := compared (m.put .X0 32768) .X17 32768
  have fr : Frame m b [.X0] := (Frame.refl.put (by decide)).cmp
  have test : b.ge = true ↔ 32768 ≤ n := by
    unfold b
    rw [compared_ge, decide_eq_true_eq, get_put, ite_eq_right (by decide), a.value]
    exact Store.ofNat_ge (by decide) (by omega)
  scan_pc L.basedEnd .. L.basedEnd_8
  simp only [get_put, ite_true, BitVec.shiftLeft_zero]
  change ∃ g t, _ ∧ exec (gas+6) (if !b.ge then pc%L.finishBased else pc%L.basedEnd_12) b = _ ∧ _
  by_cases high : 32768 ≤ n
  · rw [test.mpr high, ite_eq_right (by decide)]
    obtain ⟨t, run, ft, held⟩ := negative (a.keep fr) fit high gas
    exact ⟨gas, t, Nat.le_refl _, run, (fr.weaken (by decide)).trans (ft.weaken (by decide)), held⟩
  · rw [ite_eq_left (by simpa using mt test.mp high), more (step%L.finishBased _)]
    exact ⟨_, _, by omega, rfl, fr.weaken (by decide), positive (a.keep fr) (by omega)⟩

end Flow.Expression.Radix

end_images

end GWBasic.Proofs.Interactive.Entry

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

namespace Radix

open Spec.Parser (unsigned digit)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {budget : Nat} {kind : Option NumericType} {finish : Finish}
variable {r : Base} {b : UInt8} {d : Nat} {original : Code}

theorem finishDigits (h : Context s p stop st xs m) (a : Acc r n m) (fit : n < r.limit)
    (last : decode r (head xs) = none) (used : Consumed original xs)
    (base : reserve p ≤ budget) (lo : budget + cost xs + 317 ≤ gas) :
    Step s p stop st original budget (result r n xs) (exec gas r.finishPC m) := by
  rw [stopDigit h.cur.ok h.free last fit]
  by_cases dec : r = .decimal
  · subst r
    exact resolved h (positive a fit) used base (by omega)
  have pc : r.finishPC = pc%L.basedEnd ∧ r.limit = 65536 := by cases r <;> first | contradiction | decide
  rw [pc.2] at fit
  obtain ⟨j, rfl⟩ := splitGas gas 9
  obtain ⟨g, t, fuel, run, fr, out⟩ := word a fit j
  rw [pc.1, run]
  exact resolved (h.keep fr) out used base (by omega)

end Radix

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
