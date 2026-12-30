import GWBasic.Proofs.Interactive.Decimal.Buffer
import GWBasic.Proofs.Interactive.Packed.Encoding

/-! Final storage of a positive single or double, including zero and
the saturated value after an overflow warning. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
open GWBasic.Proofs.Interactive.Entry.Packed (Number Normal Storable)

variable {w : Environment} {n i gas reserve : Nat} {xs out : List UInt8}
  {s t : CPU.State} {prec : Precision} {x : Magnitude}

theorem float_payload (regs : Number prec x s) (ok : Storable prec x)
    (sign : s.get .X23 = 0) : Payload s (valueBytes (Spec.MBF.pack prec false x)) := by
  rw [← Packed.encoded_float ok]
  intro a t fits pos keep gas
  have length : (Packed.encoded (Packed.lowCount prec) (x.m/256) (.ofNat 64 x.e.toNat)).length =
      Packed.lowCount prec + 2 := by simp [Packed.encoded, littleEndian]
  rw [length] at fits
  have code := (keep .X15 (by decide)).trans (regs.code.trans (Packed.width_size prec))
  obtain ⟨g, u, enough, write, last, run⟩ :=
    Packed.write_float pos fits code (Packed.lowCount_width prec)
      ((keep .X23 (by decide)).trans sign) gas
  have exp : t.get .X14 = .ofNat 64 x.e.toNat := by
    rw [keep _ (by decide), regs.exponent, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg ok.nonnegative]
  rw [keep _ (by decide), regs.mantissa, exp] at write
  rw [length]
  exact ⟨g, u, enough, write, last, run⟩

def tag (prec : Precision) : UInt8 := match prec with
  | .single => 29
  | .double => 31

theorem float_tag (code : s.get .X15 = widthCode prec) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [.X1] ∧ CPU.byte (t.get .X1) = tag prec ∧
      exec (gas+4) pc%L.storeLiteral s = exec g pc%L.emitLiteral t := by
  scan_pc L.storeLiteral .. L.storeLiteral_8
  cases prec with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, get_put, code, widthCode])]
    refine ⟨gas+1, _, by omega, ?_, ?_, rfl⟩
    · keep_registers
    · rw [get_compared, get_put, ite_eq_left rfl]; rfl
  | double =>
    rw [ite_eq_right (by simp [compared_eq, get_put, code, widthCode]), more (step%L.storeLiteral_12 _)]
    refine ⟨gas, _, Nat.le_refl _, ?_, ?_, rfl⟩
    · keep_registers
    · rw [get_put, ite_eq_left rfl]; rfl

theorem store_float (h : Tape w n i xs out false s) (regs : Number prec x s)
    (ok : Storable prec x) (sign : s.get .X23 = 0)
    (room : out.length + 9 + 9*xs.length ≤ 4095) (_ : x.m % 256 = 0)
    (fuel : reserve + 4 + allowance xs + 90 ≤ gas) :
    Written w n out xs reserve (Spec.MBF.pack prec false x, false) (exec gas pc%L.storeLiteral s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 4
  obtain ⟨g, t, enough, fr, byte, run⟩ := float_tag regs.code k
  obtain ⟨l, rfl⟩ := splitGas g 86
  have space : out.length + (tag prec :: valueBytes (Spec.MBF.pack prec false x)).length +
      9*xs.length ≤ 4095 := by
    rw [← Packed.encoded_float ok]
    cases prec <;> simp [Packed.encoded, Packed.lowCount, littleEndian] <;> omega
  have payload : Payload t (valueBytes (Spec.MBF.pack prec false x)) :=
    float_payload (regs.frame fr) ok ((fr.reg _ (by decide)).trans sign)
  obtain ⟨j, g, u, ready, left, go⟩ := emit_literal (tape_frame h fr) space byte @payload l
  have eq : tokenBytes (.numeric (Spec.MBF.pack prec false x)) =
      tag prec :: valueBytes (Spec.MBF.pack prec false x) := by cases prec <;> rfl
  refine ⟨_, ⟨j, g, u, ?_, by omega, go⟩, run⟩
  rw [eq]; exact ready

end Decimal
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
