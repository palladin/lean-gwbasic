import GWBasic.Proofs.Interactive.Display.Trace

/-! The unsigned printer removes digits from the most significant
end. Relate that order to Lean's decimal conversion. -/

namespace GWBasic.Proofs.Interactive.Entry.Display

def digit (n : Nat) := (n+48).toUInt8

def padded : Nat → Nat → List UInt8
  | 0, _ => []
  | k+1, n => digit (n / 10^k) :: padded k (n % 10^k)

/-- X21 is ten to this power and X6 is one more than the power. -/
structure Width (n k : Nat) : Prop where
  lower : k = 0 ∨ 10^k ≤ n
  upper : n < 10^(k+1)

theorem padded_length (k n : Nat) : (padded k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [padded, List.length_cons, ih]

private theorem padded_end (k n : Nat) (bound : n < 10^(k+1)) :
    padded (k+1) n = padded k (n / 10) ++ [digit (n % 10)] := by
  induction k generalizing n with
  | zero =>
    rw [padded, padded, padded, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (by exact bound : n < 10)]
    rfl
  | succ k ih =>
    rw [padded, ih _ (Nat.mod_lt _ (by exact Nat.pow_pos (by decide))), padded, List.cons_append]
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private theorem utf8 (n : Nat) (lt : n < 10) :
    encoded (String.ofList [n.digitChar]) = [digit n] := by
  have check : ∀ i : Fin 10, encoded (String.ofList [i.val.digitChar]) = [digit i.val] := by
    decide +kernel
  exact check ⟨_, lt⟩

theorem Width.bytes {n k} (h : Width n k) : encoded (toString n) = padded (k+1) n := by
  induction k generalizing n with
  | zero =>
    have small : n < 10 := h.upper
    rw [Nat.toString_eq_ofList_toDigits, Nat.toDigits_of_lt_base small, utf8 _ small,
      padded, Nat.pow_zero, Nat.div_one, padded]
  | succ k ih =>
    have lower : 10^(k+1) ≤ n := h.lower.resolve_left (by omega)
    have upper := h.upper
    have le : 10 ≤ n := by
      rw [Nat.pow_succ] at lower
      have := Nat.pow_pos (n := k) (by decide : 0 < 10)
      omega
    have next : Width (n/10) k := by
      rw [Nat.pow_succ] at lower upper
      exact ⟨Or.inr (by omega), by omega⟩
    rw [padded_end _ _ h.upper, ← ih next, Nat.toString_eq_ofList_toDigits,
      Nat.toDigits_of_base_le (by decide) le, String.ofList_append, encoded_append,
      utf8 _ (Nat.mod_lt n (by decide)), Nat.toString_eq_ofList_toDigits]

theorem Width.count {n k} (h : Width n k) : (toString n).length = k+1 := by
  rw [← String.length_toList, Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  induction k generalizing n with
  | zero => rw [Nat.toDigits_of_lt_base (show n < 10 from h.upper)]; rfl
  | succ k ih =>
    have lower : 10^(k+1) ≤ n := h.lower.resolve_left (by omega)
    have upper := h.upper
    rw [Nat.pow_succ] at lower upper
    have := Nat.pow_pos (n := k) (by decide : 0 < 10)
    rw [Nat.toDigits_of_base_le (by decide) (by omega), List.length_append, List.length_singleton]
    rw [ih ⟨Or.inr (by omega), by omega⟩]

end GWBasic.Proofs.Interactive.Entry.Display
