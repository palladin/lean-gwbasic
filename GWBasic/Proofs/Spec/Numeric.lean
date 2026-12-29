import GWBasic.Spec.Values

/-! Numeric conversions and typed scalar storage. -/

namespace GWBasic.Proofs

open GWBasic.Spec GWBasic.Spec.MBF

/-- Conversion preserves the requested numeric type. -/
theorem converted_kind {dest v result} (h : Value.convert dest v = some result) :
    result.kind = dest := by
  cases dest <;> cases v <;> simp only [Value.convert] at h <;>
    (try split at h) <;> cases h <;> rfl

/-- Integer conversion checks the rounded value, including both endpoints. -/
theorem integer_conversion (v : Value) :
    (v.convert .integer).isSome = true ↔ -32768 ≤ v.nearest ∧ v.nearest ≤ 32767 := by
  cases v with
  | integer n =>
    have lo := n.le_toInt
    have hi := n.toInt_lt
    simp [Value.convert, Value.nearest, Value.negative, Int16.lt_iff_toInt_lt]
    split <;> omega
  | single n | double n => simp [Value.convert]

private theorem read_other {x y : Variable} (ne : y ≠ x) (vars : Values) :
    (vars.filter (·.1 != x)).lookup y = vars.lookup y := by
  induction vars with
  | nil => rfl
  | cons pair vars ih =>
    obtain ⟨k, v⟩ := pair
    by_cases h : k = x
    · subst k
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr ne, ih]
    · simp [List.lookup_cons, h, ih]

/-- Project the result after any recoverable warnings. -/
def outcome : Evaluation α → Option α
  | .error _ => none
  | .ok value => some value
  | .overflow rest | .divisionByZero rest => outcome rest

private theorem outcome_bind (result : Evaluation α) (next : α → Evaluation β) :
    outcome (result.bind next) = (outcome result).bind (fun v => outcome (next v)) := by
  induction result with
  | ok _ | error _ => rfl
  | overflow _ ih | divisionByZero _ ih => exact ih

theorem coerced_kind {dest v result} (h : outcome (Value.coerceTo dest v) = some result) :
    result.kind = dest := by
  cases cv : v.convert dest with
  | some w =>
    simp [Value.coerceTo, cv, outcome] at h
    exact h ▸ converted_kind cv
  | none =>
    simp only [Value.coerceTo, cv] at h
    split at h
    · rename_i eq
      simp only [outcome, Option.some.injEq] at h
      subst result
      exact (beq_iff_eq.mp eq).symm
    · cases h

/-- Every successful assignment updates precisely one slot. Variables
with identical letters but different suffixes keep their old values. -/
theorem assign_spec {before after : Values} {x : Variable} {v : Value}
    (h : outcome (assign before x v) = some after) :
    outcome (v.coerceTo x.kind) = some (after.read x) ∧ (after.read x).kind = x.kind ∧
    ∀ y, y ≠ x → after.read y = before.read y := by
  rw [assign, outcome_bind] at h
  cases cv : outcome (v.coerceTo x.kind) with
  | none => simp [cv] at h
  | some w =>
    simp [cv, outcome, Values.write] at h
    cases h
    have eq := coerced_kind cv
    refine ⟨?_, ?_, ?_⟩
    · simp [Values.read]
    · simpa [Values.read, List.lookup_cons] using eq
    · intro y ne
      simp [Values.read, List.lookup_cons, beq_eq_false_iff_ne.mpr ne, read_other ne]

/-- The quotient and remainder calculation in the AArch64 divideTen
routine avoids forming 4*m in a 64-bit register. -/
theorem divTen_quotient (m : Nat) (positive : 0 < m) :
    (4 * m - 1) / 5 = (m - 1) / 5 * 4 + min ((m - 1) % 5) 3 := by
  omega

private theorem widened_bits (w : UInt32) :
    (w.toUInt64 <<< 32).toNat = w.toNat * 4294967296 := by
  rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.shiftLeft_eq]
  change w.toNat * 4294967296 % 18446744073709551616 = _
  have := w.toNat_lt
  omega

private theorem rounded_exact (m : Nat) (e : Int) (bound : m < 2^24) :
    Magnitude.rounded ⟨m * 256, e⟩ .single true = ⟨m * 256, e⟩ := by
  simp [Magnitude.rounded, Precision.width, show ¬ 16777216 ≤ m by omega]

/-- Every canonical MBF single survives widening to double and narrowing
back to single, with the original sign, exponent and fraction. -/
theorem single_roundtrip (w : UInt32)
    (canonical : w = 0 ∨ w.toNat / 16777216 ≠ 0) :
    ((Value.single ⟨w⟩).convert .double).bind (Value.convert .single) =
      some (.single ⟨w⟩) := by
  rcases canonical with rfl | nz
  · decide +kernel
  have hw := w.toNat_lt
  simp only [Value.convert, Option.bind, Value.negative, widened_bits]
  have e : w.toNat * 4294967296 / 72057594037927936 = w.toNat / 16777216 := by omega
  have mant :
      (36028797018963968 + w.toNat * 4294967296 % 36028797018963968) * 256 / 4294967296 =
      (8388608 + w.toNat % 8388608) * 256 := by
    rw [show 36028797018963968 = 8388608 * 4294967296 by decide,
      Nat.mul_mod_mul_right, ← Nat.add_mul, Nat.mul_right_comm, Nat.mul_div_cancel _ (by decide)]
  have bound : 8388608 + w.toNat % 8388608 < 2^24 := by omega
  simp [unpack, Precision.width, e, nz, mant, rounded_exact _ _ bound]
  simp [pack, sign, Precision.width, Nat.testBit_eq_decide_div_mod_eq, e, nz]
  rw [show 36028797018963968 = 8388608 * 4294967296 by decide,
    Nat.mul_div_mul_right _ _ (by decide), ← UInt32.toNat_inj, UInt32.toNat_ofNat']
  constructor
  · omega
  · split
    · omega
    · split <;> omega

end GWBasic.Proofs
