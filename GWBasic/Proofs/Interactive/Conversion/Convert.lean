import GWBasic.Proofs.Interactive.Conversion.ToInteger

/-! All nine source/destination combinations for the shared
conversion routine. -/

namespace GWBasic.Proofs.Interactive.Entry.Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open Packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

verify_pc 9648 .. 9668

def target (src dest : NumericType) : Int64 :=
  if src = dest then 9776 else if dest = .integer then 9724 else
  if src = .integer then 9712 else 9672

theorem select (input : s.get .X15 = width v.kind) (dest : s.get .X8 = width kind)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+6) 9648 s = exec g (target v.kind kind) t ∧ Frame s t [] := by
  execute_pc 9648 .. 9652
  by_cases same : v.kind = kind
  · rw [ite_eq_left (by simp [compared_eq, input, dest, same]), target, ite_eq_left same]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp⟩
  have ne : width kind ≠ width v.kind := by
    revert same
    generalize v.kind = k
    cases kind <;> cases k <;> decide
  rw [ite_eq_right (by simp [compared_eq, input, dest, ne]), target, ite_eq_right same]
  execute_pc 9656 .. 9660
  have int (k : NumericType) : width k = 2#64 ↔ k = .integer := by cases k <;> decide
  by_cases toInt : kind = .integer
  · rw [ite_eq_left (by simp [compared_eq, get_compared, dest, int, toInt]), ite_eq_left toInt]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp.cmp⟩
  rw [ite_eq_right (by simp [compared_eq, get_compared, dest, int, toInt]), ite_eq_right toInt]
  execute_pc 9664 .. 9668
  simp only [compared_eq, get_compared, input, beq_iff_eq, show (2 : Word) = 2#64 from rfl, int]
  exact ⟨_, _, Nat.le_refl _, rfl, Frame.refl.cmp.cmp.cmp⟩

private theorem fromFloat {bits : Nat} (num : Number p (unpack p bits) s)
    (fit : bits < 2^(p.width+8)) (sg : s.get .X23 = signWord v.negative)
    (notInt : v.kind ≠ .integer) (val : v.nearest.natAbs = (unpack p bits).nearest p) (gas : Nat) :
    ∃ g t pc, gas ≤ g ∧ exec (gas+345) 9724 s = exec g pc t ∧ Frame s t regs ∧
      Converted t (CPU.returnPC s .X30) pc (v.coerceTo .integer) := by
  rw [integerCoercion notInt, val]
  obtain ⟨g, t, pc, fuel, run, fr, done⟩ := toInteger num (storable_unpack _ _ fit) sg (gas+14)
  exact ⟨g, t, pc, by omega, run, fr, done⟩

private theorem branch (h : Holds s v) (dest : s.get .X8 = width kind) (gas : Nat) :
    ∃ g t pc, gas ≤ g ∧ exec (gas+345) (target v.kind kind) s = exec g pc t ∧ Frame s t regs ∧
      Converted t (CPU.returnPC s .X30) pc (v.coerceTo kind) := by
  by_cases same : v.kind = kind
  · subst kind
    rw [target, ite_eq_left rfl, more (at9776 _)]
    have id : v.coerceTo v.kind = .ok v := by cases v <;> rfl
    rw [id]
    exact ⟨gas+344, s, _, by omega, rfl, Frame.refl, .inl ⟨rfl, .ordinary h⟩⟩
  cases v with
  | integer z =>
    cases kind with
    | integer => exact False.elim (same rfl)
    | single =>
      obtain ⟨g, t, fuel, run, fr, val⟩ := promote (p := .single) dest h.2.2 h.1 (intBound z) (intZero z) gas
      exact ⟨g, t, _, fuel, run, fr, .inl ⟨rfl, .ordinary val⟩⟩
    | double =>
      obtain ⟨g, t, fuel, run, fr, val⟩ := promote (p := .double) dest h.2.2 h.1 (intBound z) (intZero z) gas
      exact ⟨g, t, _, fuel, run, fr, .inl ⟨rfl, .ordinary val⟩⟩
  | single f =>
    cases kind with
    | single => exact False.elim (same rfl)
    | double =>
      obtain ⟨t, run, fr, val⟩ := widen h dest (gas+339)
      exact ⟨gas+339, t, _, by omega, run, fr, .inl ⟨rfl, .ordinary val⟩⟩
    | integer =>
      exact fromFloat h.2 f.bits.toNat_lt h.1 (by intro eq; cases eq)
        (by rw [Value.nearest]; split <;> simp) gas
  | double f =>
    cases kind with
    | double => exact False.elim (same rfl)
    | single =>
      obtain ⟨g, t, fuel, run, fr, val⟩ := narrow h dest (gas+309)
      exact ⟨g, t, _, by omega, run, fr, .inl ⟨rfl, val⟩⟩
    | integer =>
      exact fromFloat h.2 f.bits.toNat_lt h.1 (by intro eq; cases eq)
        (by rw [Value.nearest]; split <;> simp) gas

theorem convert (h : Holds s v) (dest : s.get .X8 = width kind) (gas : Nat) :
    ∃ g t pc, gas ≤ g ∧ exec (gas+351) 9648 s = exec g pc t ∧ Frame s t regs ∧
      Converted t (CPU.returnPC s .X30) pc (v.coerceTo kind) := by
  obtain ⟨l, u, fuel, run, fr⟩ := select (v := v) h.width_eq dest (gas+345)
  obtain ⟨j, rfl⟩ := splitGas l 345
  obtain ⟨g, t, pc, enough, done, ft, result⟩ := branch (h.frame fr) ((fr.reg _ (by decide)).trans dest) j
  rw [fr.ret] at result
  exact ⟨g, t, pc, by omega, run.trans done, (fr.weaken (by decide)).trans ft, result⟩

end GWBasic.Proofs.Interactive.Entry.Conversion
