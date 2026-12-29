import GWBasic.Spec.Numeric.Arithmetic

namespace GWBasic.Spec.MBF

/-- MBF long division compares strictly before subtracting. A normalized
denominator runs for exactly one significand plus eight guard bits. -/
def divideDigits : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, q => q
  | n+1, r, d, q =>
    if r > d then divideDigits n (r-d) (d/2) (2*q+1)
    else divideDigits n r (d/2) (2*q)

def divide (p : Precision) (x y : Magnitude) : Magnitude :=
  let e := x.e - y.e + 129
  if x.m == 0 || e ≤ 0 then ⟨0, 0⟩ else
  let m := divideDigits (p.width + 8) x.m y.m 0
  if m < 2^(p.width + 7) then ⟨2*m, e-1⟩ else ⟨m, e⟩

end GWBasic.Spec.MBF
