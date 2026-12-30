import GWBasic.Proofs.Interactive.Decimal.Code
import GWBasic.Proofs.Interactive.Decimal.Coefficient
import GWBasic.Proofs.Interactive.Frame

/-! Correctness of accumulateDigit, including saturation of the
unsigned high limb. The branch takes three extra instructions on wrap. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Decimal

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

def arithmetic : List XReg := [.X0, .X1, .X17, .X19, .X20, .X21, .X22]

private theorem setup (s : CPU.State) (gas : Nat) :
    ∃ t, exec (gas+5) pc%L.accumulateDigit s = exec gas pc%L.accumulateDigit_20 t ∧ Frame s t [.X1, .X0, .X19, .X22] ∧
      t.get .X1 = s.get .X1 - 48 ∧ t.get .X0 = 10 ∧ t.get .X22 = 4294967296 := by
  scan_pc L.accumulateDigit .. L.accumulateDigit_16
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_put]

private theorem low (s : CPU.State) (gas : Nat) :
    let q := s.get .X17 / s.get .X22
    let r := s.get .X17 - q * s.get .X22
    ∃ t, exec (gas+4) pc%L.accumulateDigit_20 s = exec gas pc%L.accumulateDigit_36 t ∧ Frame s t [.X19, .X20] ∧
      t.get .X19 = q ∧ t.get .X20 = (r * s.get .X0 + s.get .X1) / s.get .X22 := by
  dsimp only
  scan_pc L.accumulateDigit_20 .. L.accumulateDigit_32
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_put]

private theorem upper (s : CPU.State) (gas : Nat) :
    ∃ t, exec (gas+3) pc%L.accumulateDigit_36 s = exec gas pc%L.accumulateDigit_48 t ∧ Frame s t [.X19, .X17] ∧
      t.get .X19 = (s.get .X19 * s.get .X0 + s.get .X20) / s.get .X22 ∧
      t.get .X17 = s.get .X17 * s.get .X0 + s.get .X1 := by
  scan_pc L.accumulateDigit_36 .. L.accumulateDigit_44
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_put]

private theorem combine (s : CPU.State) (gas : Nat) :
    let result := s.get .X21 * s.get .X0 + s.get .X19
    ∃ pc t, exec (gas+4) pc%L.accumulateDigit_48 s = exec gas pc t ∧ Frame s t [.X19, .X20] ∧
      t.get .X20 = result ∧ pc = if result / s.get .X0 = s.get .X21 then pc%L.saveHighLimb else pc%L.accumulateDigit_64 := by
  dsimp only
  scan_pc L.accumulateDigit_48 .. L.accumulateDigit_60
  refine ⟨_, _, rfl, ?_, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_put, compared_eq, get_compared]

theorem multiply_add (s : CPU.State) (gas : Nat) :
    let d := s.get .X1 - 48
    let lo := s.get .X17
    let hi := s.get .X21
    ∃ pc t, exec (gas+16) pc%L.accumulateDigit s = exec gas pc t ∧ Frame s t arithmetic ∧
      t.get .X17 = lo * 10 + d ∧ t.get .X20 = high lo hi d ∧
      pc = if high lo hi d / 10 = hi then pc%L.saveHighLimb else pc%L.accumulateDigit_64 := by
  obtain ⟨a, runA, fa, d, ten, base⟩ := setup s (gas+11)
  obtain ⟨b, runB, fb, q, r⟩ := low a (gas+7)
  obtain ⟨c, runC, fc, carry', product⟩ := upper b (gas+4)
  obtain ⟨pc, t, runD, fd, limb, branch⟩ := combine c gas
  have memory : Frame s t arithmetic :=
    ((fa.weaken (by decide)).trans ((fb.weaken (by decide)).trans
      ((fc.weaken (by decide)).trans (fd.weaken (by decide)))))
  have lo : b.get .X17 = s.get .X17 :=
    (fb.reg _ (by decide)).trans (fa.reg _ (by decide))
  have hi : c.get .X21 = s.get .X21 :=
    (fc.reg _ (by decide)).trans ((fb.reg _ (by decide)).trans (fa.reg _ (by decide)))
  have factor : c.get .X0 = 10 :=
    (fc.reg _ (by decide)).trans ((fb.reg _ (by decide)).trans ten)
  have carryOut : c.get .X19 = carry (s.get .X17) (s.get .X1 - 48) := by
    rw [carry', q, r, fb.reg .X22 (by decide), fb.reg .X0 (by decide),
      base, ten, d, fa.reg .X17 (by decide)]
    rfl
  refine ⟨pc, t, runA.trans (runB.trans (runC.trans runD)), memory, ?_, ?_, ?_⟩
  · rw [fd.reg .X17 (by decide), product, lo, fb.reg .X0 (by decide), ten,
      fb.reg .X1 (by decide), d]
  · rw [limb, hi, factor, carryOut]; rfl
  · rw [branch, hi, factor, carryOut]; rfl

theorem accumulate {s : CPU.State} {n : Nat}
    (val : Coefficient (s.get .X17) (s.get .X21) n)
    (digit : (s.get .X1 - 48).toNat < 10) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t arithmetic ∧
      Coefficient (t.get .X17) (t.get .X21) (n * 10 + (s.get .X1 - 48).toNat) ∧
      exec (gas+20) pc%L.accumulateDigit s = exec g pc%L.saveHighLimb_4 t := by
  obtain ⟨pc, t, run, frame, lo, hi, branch⟩ := multiply_add s (gas+4)
  have spec := val.step digit
  unfold save at spec
  rw [run, branch]
  split
  · rename_i eq
    rw [ite_eq_left eq] at spec
    rw [more (step%L.saveHighLimb _)]
    refine ⟨gas+3, _, by omega, frame.put (by decide), ?_, rfl⟩
    rw [get_put, ite_eq_right (by decide), get_put, ite_eq_left rfl, hi, lo]
    exact spec
  · rename_i ne
    rw [ite_eq_right ne] at spec
    scan_pc L.accumulateDigit_64 .. L.saveHighLimb
    refine ⟨gas, _, Nat.le_refl _, ?_, ?_, rfl⟩
    · exact (((frame.put (by decide)).put (by decide)).put (by decide)).put (by decide)
    · simp [get_put, lo]
      exact spec

end Decimal
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
