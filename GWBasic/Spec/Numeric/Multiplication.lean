import GWBasic.Spec.Numeric.MBF

namespace GWBasic.Spec.MBF.Product

/-- PC-BASIC discards a product when the working exponent is below -31.
The working exponent subtracts the bias, significand width and eight guard bits. -/
def cutoff (p : Precision) : Nat := 128 + p.width + 8 - 31

/-- Keep four guard bits. PC-BASIC treats a guard digit of 9 as an exact
half before rounding to the destination precision. -/
def guardBits (m : Nat) : Nat :=
  let q := m / 16
  (if q % 16 = 9 then q - 1 else q) * 16

/-- Multiplying two normalized fractions gives a fraction in [1/4, 1).
A product below 1/2 needs one extra left shift and one less exponent. -/
def normalize (p : Precision) (e m : Nat) : Magnitude :=
  if m = 0 ∨ e < cutoff p then ⟨0, 0⟩ else
  if m < 2^(p.width + 7) then
    if e < 130 then ⟨0, 0⟩ else ⟨guardBits (m * 2), e - 129⟩
  else ⟨guardBits m, e - 128⟩

def multiply (p : Precision) (a b : Magnitude) : Magnitude :=
  let high := a.m * b.m / 2^(p.width + 8)
  normalize p (a.e.toNat + b.e.toNat) high

end GWBasic.Spec.MBF.Product
