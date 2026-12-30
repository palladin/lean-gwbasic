import GWBasic.Proofs.Interactive.Decimal.Overflow
import GWBasic.Proofs.Interactive.Packed.Divide
import GWBasic.Proofs.Interactive.Packed.Multiply

/-! Scale by a signed power of ten. Both branches move the binary
exponent by at least three. Therefore the exact decimal power beyond
the next range boundary has no bearing on the final result. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

decimal_images

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
open GWBasic.Proofs.Interactive.Entry.Packed (Number Normal Storable)

variable {w : Environment} {n i gas reserve : Nat} {xs out : List UInt8}
  {s t : CPU.State} {prec : Precision} {x : Magnitude}

variable {up : Bool} {k j : Nat}

open Spec.MBF (scale)

def distance (up : Bool) (x : Magnitude) :=
  if up then (258 - x.e).toNat / 3 else (x.e + 2).toNat / 3

def counterWord (up : Bool) (k : Nat) : Word :=
  BitVec.ofNat 64 (if up then 1024+k else 1024-k)

def scaleStep (prec : Precision) (up : Bool) (x : Magnitude) :=
  if up then x.timesTen prec else x.divTen prec

/-- Like scale, except the first iteration is unconditional. This
also accounts for the implicit bit of zero with positive power. -/
def firstScale (prec : Precision) (up : Bool) (x : Magnitude) : Nat → Magnitude
  | 0 => x
  | j+1 => scale prec up j (scaleStep prec up x)

theorem firstScale_eq (prec : Precision) (up : Bool) (j : Nat)
    (lo : 0 < x.e) (hi : x.e ≤ 255) :
    firstScale prec up x j = scale prec up j x := by
  cases j with
  | zero => rfl
  | succ j =>
    simp [firstScale, scale, show ¬x.e ≤ 0 from by omega, show ¬x.e > 255 from by omega, scaleStep]

theorem scale_stop (prec : Precision) (up : Bool) (j : Nat) (stop : x.e ≤ 0 ∨ 255 < x.e) :
    scale prec up j x = x := by
  cases j with
  | zero => rfl
  | succ j => rw [scale, ite_eq_left (by simp; omega)]

theorem distance_bounds (lo : 0 ≤ x.e) (hi : x.e ≤ 255) (valid : x.e = 0 → up = true) :
    0 < distance up x ∧ distance up x ≤ 86 := by
  cases up <;> simp [distance] at valid ⊢ <;> omega

theorem distance_step (ok : Normal prec x.m) (lo : 0 ≤ x.e) (hi : x.e ≤ 255)
    (valid : x.e = 0 → up = true) :
    let y := scaleStep prec up x
    Normal prec y.m ∧ distance up y + 1 ≤ distance up x ∧
      -3 ≤ y.e ∧ y.e ≤ 259 := by
  cases up with
  | true =>
    obtain ⟨normal, lower, upper⟩ := Packed.mul_normal (x := x) ok
    refine ⟨normal, ?_⟩
    simp [distance, scaleStep]
    omega
  | false =>
    obtain ⟨normal, lower, upper⟩ := Packed.div_normal (x := x) ok
    refine ⟨normal, ?_⟩
    simp [distance, scaleStep] at valid ⊢
    omega

private theorem scale_tests (regs : Number prec x s) (lo : 0 ≤ x.e) (hi : x.e ≤ 255)
    (count : s.get .X16 = counterWord up k) (bound : k ≤ 768) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [] ∧ exec (gas+5) pc%L.applyPower s =
      exec g (if k = 0 then pc%L.literalRounding else if up then pc%L.applyPower_20 else pc%L.negativePower) t := by
  have small : ¬256 ≤ s.get .X14 := by
    rw [BitVec.le_def, exponent_nat regs lo (by omega)]
    change ¬256 ≤ x.e.toNat
    omega
  have number : (s.get .X16).toNat = if up then 1024+k else 1024-k := by
    rw [count, counterWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> omega)]
  have eq : s.get .X16 = 1024 ↔ k = 0 := by
    rw [← BitVec.toNat_inj, number]
    change _ = 1024 ↔ _
    split <;> omega
  scan_pc L.applyPower .. L.applyPower_4
  rw [ite_eq_right (by simp only [compared_ge, decide_eq_false small]; decide)]
  scan_pc L.applyPower_8 .. L.applyPower_12
  let t := compared (compared s .X14 256) .X16 1024
  by_cases zero : k = 0
  · rw [ite_eq_left (by simp only [compared_eq, get_compared, beq_iff_eq, eq]; exact zero),
      ite_eq_left zero]
    exact ⟨gas+1, t, by omega, Frame.refl.cmp.cmp, rfl⟩
  · rw [ite_eq_right (by simp only [compared_eq, get_compared, beq_iff_eq, eq]; exact zero),
      more (step%L.applyPower_16 _), ite_eq_right zero]
    refine ⟨gas, t, Nat.le_refl _, Frame.refl.cmp.cmp, ?_⟩
    have test : 1024 ≤ s.get .X16 ↔ up = true := by
      rw [BitVec.le_def, number]
      change 1024 ≤ _ ↔ _
      split <;> simp_all <;> omega
    simp only [t, compared_ge, get_compared, Bool.not_eq_true', decide_eq_false_iff_not,
      test, ite_not]

private theorem increase (sink : Sink w n i xs out prec s)
    (regs : Number prec x s) (ok : Normal prec x.m)
    (count : s.get .X16 = counterWord true (k+1)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Sink w n i xs out prec t ∧ Number prec (x.timesTen prec) t ∧
      t.get .X16 = counterWord true k ∧ exec (gas+32) pc%L.applyPower_20 s = exec g pc%L.applyPower t := by
  have link : Frame s (s.put .X30 pc%L.applyPower_24) [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, enough, fr, next, run⟩ :=
    Packed.Multiply.multiply (regs.frame link) ok (gas+6)
  have run := segment_exec run
  have pc : CPU.returnPC (s.put .X30 pc%L.applyPower_24) .X30 = pc%L.applyPower_24 := by
    rw [CPU.returnPC, get_put, ite_eq_left rfl]; rfl
  obtain ⟨l, rfl⟩ := splitGas g 2
  rw [pc] at run
  rw [more (step%L.applyPower_20 _), run]
  scan_pc L.applyPower_24 .. L.applyPower_28
  have step : Frame t (t.put .X16 (t.get .X16 - 1)) [.X16] := Frame.refl.put (by decide)
  refine ⟨l, _, by omega, ((sink.frame link).frame fr).frame step, next.frame step, ?_, rfl⟩
  rw [get_put, ite_eq_left rfl, fr.reg _ (by decide), link.reg _ (by decide), count]
  change BitVec.ofNat 64 (1024+(k+1)) - 1 = BitVec.ofNat 64 (1024+k)
  rw [← Nat.add_assoc, BitVec.ofNat_add (1024+k) 1]
  exact BitVec.add_sub_cancel _ _

private theorem decrease (sink : Sink w n i xs out prec s)
    (regs : Number prec x s) (ok : Normal prec x.m) (pos : 0 < x.e) (bound : x.e ≤ 255)
    (count : s.get .X16 = counterWord false (k+1)) (small : k+1 ≤ 768) (gas : Nat) :
    let y := x.divTen prec
    ∃ g t, gas ≤ g ∧ Sink w n i xs out prec t ∧ Number prec y t ∧
      (0 < y.e → t.get .X16 = counterWord false k) ∧
      exec (gas+32) pc%L.negativePower s = exec g (if y.e ≤ 0 then pc%L.literalUnderflow else pc%L.applyPower) t := by
  dsimp only
  have link : Frame s (s.put .X30 pc%L.negativePower_4) [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, enough, fr, next, run⟩ :=
    Packed.Division.divide (regs.frame link) ok (gas+11)
  have run := segment_exec run
  have pc : CPU.returnPC (s.put .X30 pc%L.negativePower_4) .X30 = pc%L.negativePower_4 := by
    rw [CPU.returnPC, get_put, ite_eq_left rfl]; rfl
  obtain ⟨l, rfl⟩ := splitGas g 6
  rw [pc] at run
  rw [more (step%L.negativePower _), run]
  have saved := (sink.frame link).frame fr
  obtain ⟨_, lo, hi⟩ := Packed.div_normal (x := x) ok
  have test : 1 ≤ t.get .X14 ∧ ¬256 ≤ t.get .X14 ↔ 0 < (x.divTen prec).e := by
    rw [BitVec.le_def, BitVec.le_def, next.exponent, BitVec.toNat_ofInt]
    change 1 ≤ _ ∧ ¬256 ≤ _ ↔ _
    omega
  scan_pc L.negativePower_4 .. L.negativePower_8
  by_cases low : 1 ≤ t.get .X14
  · rw [ite_eq_right (by simp only [compared_ge, low, decide_true]; decide)]
    scan_pc L.negativePower_12 .. L.negativePower_16
    have mid : Frame t (compared (compared t .X14 1) .X14 256) [] := Frame.refl.cmp.cmp
    by_cases wrapped : 256 ≤ t.get .X14
    · have off : (x.divTen prec).e ≤ 0 := Int.le_of_not_gt fun h => (test.mpr h).2 wrapped
      rw [ite_eq_left (by rw [compared_ge, get_compared]; exact decide_eq_true wrapped),
        ite_eq_left off]
      exact ⟨l+2, _, by omega, saved.frame mid, next.frame mid, fun _ => by omega, rfl⟩
    · have on' : 0 < (x.divTen prec).e := test.mp ⟨low, wrapped⟩
      rw [ite_eq_right (by rw [compared_ge, get_compared]; exact mt of_decide_eq_true wrapped),
        ite_eq_right (by omega)]
      scan_pc L.negativePower_20 .. L.negativePower_24
      let v := compared (compared t .X14 1) .X14 256
      have step : Frame t (v.put .X16 (v.get .X16 + 1)) [.X16] :=
        (mid.weaken (by decide)).put (by decide)
      refine ⟨l, _, by omega, saved.frame step, next.frame step, ?_, rfl⟩
      intro _
      rw [get_put, ite_eq_left rfl, mid.reg _ (by decide), fr.reg _ (by decide),
        link.reg _ (by decide), count]
      change BitVec.ofNat 64 (1024-(k+1)) + 1 = BitVec.ofNat 64 (1024-k)
      rw [show 1024-k = 1024-(k+1)+1 by omega, BitVec.ofNat_add]; rfl
  · have off : (x.divTen prec).e ≤ 0 := Int.le_of_not_gt fun h => low (test.mpr h).1
    rw [ite_eq_left (by simp only [compared_ge, decide_eq_false low]; rfl), ite_eq_left off]
    have stop : Frame t (compared t .X14 1) [] := Frame.refl.cmp
    exact ⟨l+4, _, by omega, saved.frame stop, next.frame stop, fun _ => by omega, rfl⟩

private theorem scale_once (sink : Sink w n i xs out prec s)
    (regs : Number prec x s) (ok : Normal prec x.m) (lo : 0 ≤ x.e) (bound : x.e ≤ 255)
    (valid : x.e = 0 → up = true) (count : s.get .X16 = counterWord up (k+1))
    (small : k+1 ≤ 768) (gas : Nat) :
    let y := scaleStep prec up x
    ∃ g t, gas ≤ g ∧ Sink w n i xs out prec t ∧ Number prec y t ∧
      (0 < y.e → t.get .X16 = counterWord up k) ∧
      exec (gas+32) (if up then pc%L.applyPower_20 else pc%L.negativePower) s =
        exec g (if y.e ≤ 0 then pc%L.literalUnderflow else pc%L.applyPower) t := by
  cases up with
  | false =>
    have nz : 0 < x.e := by simp at valid; omega
    exact decrease sink regs ok nz bound count small gas
  | true =>
    obtain ⟨g, t, enough, saved, next, power, run⟩ := increase sink regs ok count gas
    have := (Packed.mul_normal (x := x) ok).2.1
    have pos : ¬(scaleStep prec true x).e ≤ 0 := by
      change ¬ (x.timesTen prec).e ≤ 0; omega
    dsimp only
    rw [ite_eq_right pos]
    exact ⟨g, t, enough, saved, next, fun _ => power, run⟩

theorem range_high (sink : Sink w n i xs out prec s) (regs : Number prec x s)
    (tooBig : 255 < x.e) (bound : x.e ≤ 512)
    (fuel : reserve + 4 + allowance xs + 130 ≤ gas) :
    Written w n out xs reserve (Spec.MBF.largest prec false, true) (exec gas pc%L.applyPower s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 2
  have high : 256 ≤ s.get .X14 := by
    rw [BitVec.le_def, exponent_nat regs (by omega) bound]
    change 256 ≤ x.e.toNat; omega
  scan_pc L.applyPower .. L.applyPower_4
  rw [ite_eq_left (by rw [compared_ge]; exact decide_eq_true high)]
  exact overflow (sink.cmp .X14 256) (by omega)

/-- The machine and the source can count different numbers of
iterations. Only their counts up to the range boundary must agree. -/
theorem scale_loop (sink : Sink w n i xs out prec s)
    (regs : Number prec x s) (ok : Normal prec x.m) (lo : 0 ≤ x.e) (hi : x.e ≤ 255)
    (valid : x.e = 0 → up = true ∧ k > 0) (count : s.get .X16 = counterWord up k)
    (small : k ≤ 768) (agree : min k (distance up x) = min j (distance up x))
    (fuel : reserve + 4 + allowance xs + 170 + 37 * min k (distance up x) ≤ gas) :
    Written w n out xs reserve (finishValue prec (firstScale prec up x j)) (exec gas pc%L.applyPower s) := by
  induction k generalizing s x j gas with
  | zero =>
    have pos := (distance_bounds lo hi (fun h => (valid h).1)).1
    have ne : 0 < x.e := by
      have : x.e ≠ 0 := fun h => (Nat.lt_irrefl 0) (valid h).2
      omega
    have zero : j = 0 := by omega
    subst j
    obtain ⟨a, rfl⟩ := splitGas gas 5
    obtain ⟨g, t, enough, fr, run⟩ := scale_tests regs lo hi count small a
    rw [run, ite_eq_left rfl, firstScale]
    exact round_store (sink.frame fr) (regs.frame fr) ok ne hi (by omega)
  | succ k ih =>
    have pos := (distance_bounds lo hi (fun h => (valid h).1)).1
    obtain ⟨b, rfl⟩ := splitGas j 1
    obtain ⟨a, rfl⟩ := splitGas gas 5
    obtain ⟨g, t, enough, fr, run⟩ := scale_tests regs lo hi count small a
    obtain ⟨c, rfl⟩ := splitGas g 32
    obtain ⟨g, u, spare, saved, next, power, go⟩ := scale_once (sink.frame fr) (regs.frame fr)
      ok lo hi (fun h => (valid h).1) ((fr.reg _ (by decide)).trans count) small c
    rw [run, ite_eq_right (Nat.succ_ne_zero _), go, firstScale]
    obtain ⟨normal, dec, lower, upper⟩ := distance_step ok lo hi (fun h => (valid h).1)
    split
    · rename_i low
      rw [scale_stop _ _ _ (Or.inl low)]
      unfold finishValue
      rw [ite_eq_left (by exact low)]
      exact underflow saved (by omega)
    · rename_i positive
      by_cases over : 255 < (scaleStep prec up x).e
      · rw [scale_stop _ _ _ (Or.inr over), finish_overflow _ over]
        exact range_high saved next over (by omega) (by omega)
      · have pos' := Int.lt_of_not_ge positive
        have hi' := Int.le_of_not_gt over
        rw [← firstScale_eq _ _ _ pos' hi']
        exact ih saved next normal (by omega) hi' (fun _ => by omega) (power pos')
          (by omega) (by omega) (by omega)

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
