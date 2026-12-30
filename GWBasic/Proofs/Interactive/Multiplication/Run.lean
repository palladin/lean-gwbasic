import GWBasic.Proofs.Interactive.Multiplication.Normalize
import GWBasic.Proofs.Interactive.Addition.Order

/-! The narrow path takes the upper 32 bits of MUL. UMULH returns the
upper 64 bits of a full-width product directly. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic.Multiply

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF Spec.MBF.Product
open_packed

variable {s t : CPU.State} {p : Precision} {gas n m e : Nat} {neg other : Bool} {x y : Magnitude}

verify_pc L.productFloat .. L.productSingle_16

private abbrev scratch : List XReg := [.X0,.X14,.X17,.X19,.X20,.X22]

set_option maxHeartbeats 600000 in
theorem run (left : Second s x neg) (right : Number p y s)
    (sign : s.get .X23 = signWord other) (a : Storable p x) (b : Storable p y)
    (lo : n+106 ≤ gas) :
    Done s (exec gas pc%L.productFloat s) n
      (Spec.MBF.finish p (neg != other) (multiply p x y)) := by
  obtain ⟨ax,hx,_⟩ := limits a
  obtain ⟨ay,hy,_⟩ := limits b
  have expo : (s.get .X7 + s.get .X14).toNat = x.e.toNat+y.e.toNat := by
    rw [BitVec.toNat_add,left.expo,right.exponent,expNat ax (by omega),expNat ay (by omega)]
    omega
  have next {g t} (fr : Frame s t scratch) (exp : t.get .X14 = s.get .X7 + s.get .X14)
      (man : (t.get .X17).toNat = x.m*y.m / 2^(p.width+8))
      (threshold : (t.get .X20).toNat = cutoff p) (half : (t.get .X22).toNat = 2^(p.width+7))
      (fuel : n+96 ≤ g) :
      Done s (exec g pc%L.productNormalize t) n
        (Spec.MBF.finish p (neg != other) (multiply p x y)) := by
    exact (normalizeRun ((fr.reg _ (by decide)).trans right.code)
      ((fr.reg _ (by decide)).trans left.sign) ((fr.reg _ (by decide)).trans sign)
      (by rw [exp,expo]) man threshold half (by omega) (range a b) fuel).before fr
  obtain ⟨k,rfl⟩ := splitGas gas 10
  scan_pc L.productFloat .. L.productFloat_16
  cases p with
  | single =>
    rw [ite_eq_left (by simp [compared_eq,get_put,right.code,widthCode])]
    scan_pc L.productSingle .. L.productSingle_16
    apply next
    · keep_registers
    · simp [get_put,get_compared]
    · have h := upper a b
      simp [Precision.width] at h
      simp [get_put,get_compared,BitVec.toNat_udiv,BitVec.toNat_mul,left.man,right.mantissa,
        Precision.width,Nat.mod_eq_of_lt h]
    · simp [get_put,cutoff,Precision.width]
    · simp [get_put,get_compared,Precision.width]
    · omega
  | double =>
    rw [ite_eq_right (by simp [compared_eq,get_put,right.code,widthCode])]
    scan_pc L.productDouble .. L.productDouble_12
    apply next
    · keep_registers
    · simp [get_put,get_compared]
    · simp [get_put,get_compared,highProduct_toNat,left.man,right.mantissa,Precision.width]
    · simp [get_put,cutoff,Precision.width]
    · simp [get_put,get_compared,Precision.width]
    · omega

end Arithmetic.Multiply
end_images

end GWBasic.Proofs.Interactive.Entry
