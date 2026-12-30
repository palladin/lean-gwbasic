import GWBasic.Proofs.Interactive.Decimal.Number

/-! E and D use the same signed exponent. The implementation saturates
the absolute value at 512, large enough to exceed the MBF exponent
range even after accounting for a full line of fractional digits. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

decimal_images

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {negative : Bool} {width : Word} {es : List UInt8}

def fixedRegs : List XReg := [.X23, .X5, .X6, .X8, .X17, .X21]

theorem Registers.frame {rs : List XReg} (fields : Registers i out p ds s)
    (fr : Frame s t rs) (keep : ∀ r ∈ fixedRegs, r ∉ rs := by decide) :
    Registers i out p ds t :=
  fields.keep (Nat.le_refl _) (fun r hr => fr.reg r (keep r hr))

def power (es : List UInt8) := min (coefficient (chars es)) 512

structure Exponent (out : List UInt8) (p : Part) (ds : List UInt8) (negative : Bool)
    (width : Word) (i : Nat) (es : List UInt8) (s : CPU.State) : Prop
    extends Registers i out p ds s where
  sign : s.get .X14 = mode negative
  sizeCode : s.get .X15 = width
  exponent : s.get .X16 = .ofNat 64 (power es)

private theorem next_power (val : s.get .X1 = CPU.widen b) (d : digit b)
    (old : s.get .X16 = .ofNat 64 (power es)) :
    let v := s.get .X16 * 10 + (s.get .X1 - 48)
    (if 512 ≤ v then 512 else v) = BitVec.ofNat 64 (power (es ++ [b])) := by
  let v := s.get .X16 * 10 + (s.get .X1 - 48)
  have size : (CPU.widen b - 48).toNat < 10 := Nat.lt_of_not_ge (fun ge => (Reader.bySub b).mp ge d)
  have bound : power es ≤ 512 := Nat.min_le_right _ _
  have mag : v.toNat = power es * 10 + (CPU.widen b - 48).toNat := by
    unfold v
    rw [val, old, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    change (power es % 2^64 * 10 % 2^64 + (CPU.widen b - 48).toNat) % 2^64 = _
    omega
  have val' : coefficient (chars (es ++ [b])) =
      coefficient (chars es) * 10 + (CPU.widen b - 48).toNat := plus_digit none es d
  change (if 512 ≤ v then 512 else v) = _
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (show power (es ++ [b]) < 2^64 from Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))]
  unfold power at mag ⊢
  rw [val']
  split
  · rename_i large
    rw [BitVec.le_def, mag] at large
    change 512 ≤ _ at large
    change 512 = _
    omega
  · rename_i small
    rw [BitVec.le_def, mag] at small
    change ¬512 ≤ _ at small
    omega

private theorem update_power (s : CPU.State) (gas : Nat) :
    let v := s.get .X16 * 10 + (s.get .X1 - 48)
    ∃ g t, gas ≤ g ∧ exec (gas+6) pc%L.exponentChar_32 s = exec g pc%L.exponentDigit t ∧
      Frame s t [.X1, .X0, .X16] ∧ t.get .X16 = if 512 ≤ v then 512 else v := by
  dsimp only
  scan_pc L.exponentChar_32 .. L.exponentChar_48
  simp only [compared_ge, get_put, ite_true, reduceCtorEq, ite_false,
    Bool.not_eq_true', decide_eq_false_iff_not]
  split
  · refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared]
  · rename_i large
    rw [more (step%L.exponentChar_52 _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · rw [ite_eq_left (Classical.not_not.mp large)]; simp [get_put]

theorem exponent_digits (out : List UInt8) (p : Part) (ds : List UInt8) (negative : Bool)
    (width : Word) : DigitsLoop pc%L.exponentChar pc%L.exponentChar_32 pc%L.exponentEnd
      (fun _ => out ++ stage p ds) (Exponent out p ds negative width) := by
  refine ⟨exponent_look, ?_, ?_⟩
  · intro i j es s t state le fr
    have same := state.toRegisters.frame fr
    exact ⟨same.keep le (fun _ _ => rfl), (fr.reg _ (by decide)).trans state.sign,
      (fr.reg _ (by decide)).trans state.sizeCode, (fr.reg _ (by decide)).trans state.exponent⟩
  · intro w n i b xs es target s h state d val gas
    obtain ⟨g, t, enough, run, fr, updated⟩ := update_power s (gas+31)
    obtain ⟨k, rfl⟩ := splitGas g 3
    have next := tape_frame h fr
    have fields := state.toRegisters.frame fr
    let u := t.put .X4 (t.get .X2 + 1)
    have ready := (next.put .X4 (t.get .X2 + 1)).advance
    have kept : Frame t (advance u) [.X4, .X2] :=
      (Frame.refl.put (by decide)).put (by decide)
    have preserved := fields.frame kept
    rw [run]
    scan_pc L.exponentDigit .. L.exponentBlank_4
    refine ⟨k, advance u, by omega, rfl, ready,
      ⟨preserved.keep (Nat.le_succ _) (fun _ _ => rfl), ?_, ?_, ?_⟩, ?_⟩
    · exact (kept.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans state.sign)
    · exact (kept.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans state.sizeCode)
    · rw [kept.reg _ (by decide), updated]
      exact next_power val d state.exponent
    · simp [advance, u, get_put, next.source, BitVec.ofNat_add]

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
