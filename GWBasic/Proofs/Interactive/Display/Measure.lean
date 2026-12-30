import GWBasic.Proofs.Interactive.Display.Digits
import GWBasic.Proofs.Text.Display
import GWBasic.Proofs.Interactive.Store.Find

/-! The power loop compares n / 10 with successive powers of ten.
The unsigned inputs here are the magnitudes of 16-bit integers and
line numbers. -/

namespace GWBasic.Proofs.Interactive.Entry.Display

display_images

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Store (ofNat_ge)

verify_pc L.measure .. L.measured

theorem digits16 {n : Nat} (small : n ≤ 65535) : ∃ k, k ≤ 4 ∧ Width n k := by
  suffices ∀ m : Nat, n < 10^(m+1) → ∃ k, k ≤ m ∧ Width n k from this 4 (by omega)
  intro m
  induction m with
  | zero => intro lt; exact ⟨0, Nat.le_refl _, .inl rfl, lt⟩
  | succ k ih =>
    intro lt
    by_cases h : n < 10^(k+1)
    · obtain ⟨i, le, w⟩ := ih h
      exact ⟨_, by omega, w⟩
    · exact ⟨k+1, Nat.le_refl _, .inr (by omega), lt⟩

theorem divNat {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    BitVec.ofNat 64 x / .ofNat 64 y = .ofNat 64 (x / y) := by
  rw [← BitVec.toNat_inj, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

abbrev measureRegs : List XReg := [.X0, .X6, .X20, .X21]

variable {s : CPU.State} {n i k : Nat}

theorem power_bound (bound : k ≤ 4) : 10^k < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 10) bound) (by decide)

private theorem power (small : n ≤ 65535) (w : Width n k) (bound : k ≤ 4)
    (gas r : Nat) (left : i+r = k)
    (div : s.get .X20 = .ofNat 64 (n/10)) (ten : s.get .X0 = 10)
    (size : s.get .X6 = .ofNat 64 (i+1)) (p : s.get .X21 = .ofNat 64 (10^i)) :
    ∃ t, segment (gas+3+5*r) pc%L.power s = segment gas (CPU.returnPC s .X30) t ∧
      Frame s t measureRegs ∧ t.get .X6 = .ofNat 64 (k+1) ∧ t.get .X21 = .ofNat 64 (10^k) := by
  induction r generalizing i s with
  | zero =>
    have : i = k := by omega
    subst i
    have test : (!decide (s.get .X21 ≤ s.get .X20)) = true := by
      rw [p, div, Bool.not_eq_true', decide_eq_false_iff_not,
        ofNat_ge (power_bound bound) (by omega), Nat.not_le,
        Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
      exact w.upper
    rw [Nat.mul_zero, Nat.add_zero, internal (step%L.power _), BitVec.shiftLeft_zero,
      internal (step%L.power_4 _), compared_ge, ite_eq_left test, internal (step%L.measured _)]
    exact ⟨_, rfl, Frame.refl.cmp, size, p⟩
  | succ r ih =>
    have next : 10^(i+1) ≤ n := Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by omega : i+1 ≤ k)) (w.lower.resolve_left (by omega))
    have test : ¬(!decide (s.get .X21 ≤ s.get .X20)) = true := by
      rw [p, div, Bool.not_eq_true', decide_eq_false_iff_not,
        ofNat_ge (power_bound (by omega)) (by omega)]
      rw [Nat.pow_succ] at next
      omega
    let a := compared s .X20 (s.get .X21)
    let t := (a.put .X21 (s.get .X21 * s.get .X0)).put .X6 (s.get .X6 + 1)
    have fr : Frame s t measureRegs := by unfold t a; keep_registers
    have idx : t.get .X21 = .ofNat 64 (10^(i+1)) := by
      simp [t, p, ten, get_put, Nat.pow_succ, BitVec.ofNat_mul]
    obtain ⟨u, run, fr', count, high⟩ := ih (i := i+1) (s := t) (by omega)
      (by simp [t, a, get_put, get_compared, div]) (by simp [t, a, get_put, get_compared, ten])
      (by simp [t, get_put, size, BitVec.ofNat_add]) idx
    rw [fr.ret] at run
    refine ⟨u, ?_, fr.trans fr', count, high⟩
    rw [Nat.mul_succ, ← Nat.add_assoc, internal (step%L.power _), BitVec.shiftLeft_zero,
      internal (step%L.power_4 _), compared_ge, ite_eq_right test]
    display_pc L.power_8 .. L.power_16
    simpa [t, a, get_put, get_compared] using run

theorem measure (small : n ≤ 65535) (w : Width n k) (bound : k ≤ 4)
    (value : s.get .X16 = .ofNat 64 n) (gas : Nat) :
    ∃ t, segment (gas+7+5*k) pc%L.measure s = segment gas (CPU.returnPC s .X30) t ∧
      Frame s t measureRegs ∧ t.get .X6 = .ofNat 64 (k+1) ∧ t.get .X21 = .ofNat 64 (10^k) := by
  let a := (((s.put .X6 1).put .X21 1).put .X0 10).put .X20 (.ofNat 64 (n/10))
  have fr : Frame s a measureRegs := by unfold a; keep_registers
  obtain ⟨t, run, fr', size, p⟩ := power (s := a) (i := 0) small w bound gas k (by omega)
    (by simp [a, get_put]) (by simp [a, get_put]) (by simp [a, get_put]) (by simp [a, get_put])
  rw [fr.ret] at run
  refine ⟨t, ?_, fr.trans fr', size, p⟩
  rw [show gas+7+5*k = gas+3+5*k+4 by omega]
  display_pc L.measure .. L.measure_12
  have div : BitVec.ofNat 64 n / 10#64 = .ofNat 64 (n/10) :=
    divNat (by omega) (by decide : 10 < 2^64)
  simpa [a, get_put, value, div] using run

end_images

end GWBasic.Proofs.Interactive.Entry.Display
