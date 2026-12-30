import GWBasic.AArch64.Machine

namespace GWBasic.AArch64.Machine

private def digits (xs : List UInt8) : Nat :=
  xs.foldr (fun b n => n * 256 + b.toNat) 1

private theorem digits_pos (xs) : 0 < digits xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons b xs ih =>
    change 0 < digits xs * 256 + b.toNat
    omega

private theorem digits_injective : Function.Injective digits := by
  intro xs
  induction xs with
  | nil =>
    intro ys same
    cases ys with
    | nil => rfl
    | cons b bs =>
      change 1 = digits bs * 256 + b.toNat at same
      have := digits_pos bs
      omega
  | cons a xs ih =>
    intro ys same
    cases ys with
    | nil =>
      change digits xs * 256 + a.toNat = 1 at same
      have := digits_pos xs
      omega
    | cons b ys =>
      change digits xs * 256 + a.toNat = digits ys * 256 + b.toNat at same
      have := a.toNat_lt
      have := b.toNat_lt
      have head : a = b := UInt8.toNat_inj.mp (by omega)
      have tail : xs = ys := ih (by omega)
      rw [head, tail]

/-- Every label, including a string with leading NULs, has its own key. -/
theorem labelKey_injective : Function.Injective labelKey := by
  intro a b same
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  apply List.reverse_inj.mp
  apply digits_injective
  simp only [digits, List.foldr_reverse]
  exact same

end GWBasic.AArch64.Machine
