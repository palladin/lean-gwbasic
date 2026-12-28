import GWBasic.Proofs.Interactive.Frame

/-! The shared MBF register convention. X14 is a signed exponent
in a 64-bit register. X17 retains eight guard bits during scaling. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64
open Spec.MBF (Precision Magnitude)
open Kraken.AArch64 (XReg)

def widthCode (prec : Precision) : Word := match prec with
  | .single => 4
  | .double => 8

namespace Packed

def Normal (prec : Precision) (m : Nat) : Prop :=
  2^(prec.width + 7) ≤ m ∧ m < 2^(prec.width + 8)

def Storable (prec : Precision) (x : Magnitude) :=
  x = ⟨0, 0⟩ ∨ Normal prec x.m ∧ 0 < x.e ∧ x.e ≤ 255

def lowCount : Precision → Nat
  | .single => 2
  | .double => 6

theorem lowCount_width (prec : Precision) : lowCount prec = 2 ∨ lowCount prec = 6 := by
  cases prec <;> decide

theorem Normal.fits {prec : Precision} {m : Nat} (h : Normal prec m) : m < 2^64 := by
  cases prec <;> simp [Normal, Precision.width] at h <;> omega

theorem Normal.nonzero {prec : Precision} {m : Nat} (h : Normal prec m) : m ≠ 0 := by
  cases prec <;> simp [Normal, Precision.width] at h <;> omega

structure Number (prec : Precision) (x : Magnitude) (s : CPU.State) : Prop where
  code : s.get .X15 = widthCode prec
  exponent : s.get .X14 = .ofInt 64 x.e
  mantissa : (s.get .X17).toNat = x.m

theorem Number.frame {prec x s t} {rs : List XReg} (h : Number prec x s)
    (fr : Frame s t rs) (fixed : ∀ r ∈ [XReg.X15, .X14, .X17], r ∉ rs := by decide) :
    Number prec x t := by
  refine ⟨(fr.reg _ (fixed _ (by decide))).trans h.code,
    (fr.reg _ (fixed _ (by decide))).trans h.exponent, ?_⟩
  rw [fr.reg _ (fixed _ (by decide)), h.mantissa]

theorem width_size (prec : Precision) : widthCode prec = .ofNat 64 (lowCount prec + 2) := by
  cases prec <;> rfl

theorem Storable.nonnegative {prec x} (ok : Storable prec x) : 0 ≤ x.e := by
  rcases ok with rfl | ⟨_, pos, _⟩
  · exact Int.le_refl _
  · omega

end Packed
end GWBasic.Proofs.Interactive.Entry
