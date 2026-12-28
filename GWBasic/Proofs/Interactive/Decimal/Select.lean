import GWBasic.Proofs.Interactive.Decimal.Marker
import GWBasic.Proofs.Interactive.Packed.Format

/-! Selection of the binary token format. A plain whole number below
32768 fits Int16. Otherwise the digit count can promote a single
to a double, but cannot demote a forced double. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Spec.Workspace} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

open Spec.MBF (Precision)
variable {wide : Bool} {z : Int}

def magnitude (p : Part) (ds : List UInt8) := coefficient (chars (raw p ds))
def integer (p : Part) (ds : List UInt8) := !p.isSome && magnitude p ds < 32768

theorem Coefficient.small {lo hi : Word} {n : Nat} (h : Coefficient lo hi n) :
    n < 32768 ↔ hi = 0 ∧ ¬32768 ≤ lo := by
  unfold Coefficient at h
  rw [← BitVec.toNat_inj, BitVec.le_def]
  change n < 32768 ↔ hi.toNat = 0 ∧ ¬32768 ≤ lo.toNat
  omega

theorem Coefficient.exact {lo hi : Word} {n : Nat} (h : Coefficient lo hi n)
    (small : n < 2^127) : hi.toNat * 2^64 + lo.toNat = n := by
  unfold Coefficient at h
  omega

theorem is_integer (h : Registers i out p ds s) (size : i ≤ 255) :
    integer p ds = true ↔ s.get .X8 = 0 ∧ s.get .X21 = 0 ∧ ¬32768 ≤ s.get .X17 := by
  have point : (!p.isSome) = true ↔ s.get .X8 = 0 := by
    rw [h.point]
    cases p with
    | none => exact iff_of_true rfl rfl
    | some whole =>
      have bound := h.size
      simp only [raw, List.length_append] at bound
      change false = true ↔ BitVec.ofNat 64 (ds.length+1) = 0
      rw [word_zero (by omega)]
      simp
  rw [integer, Bool.and_eq_true, decide_eq_true_eq, point, magnitude, h.value.small]

theorem choose_format (h : Registers i out p ds s) (size : i ≤ 255) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [.X19] ∧
      exec (gas+7) pc%L.literalDefault s = exec g (if integer p ds then pc%L.literalDefault_28 else pc%L.autoPrecision) t := by
  have ok := is_integer h size
  execute_pc L.literalDefault .. L.literalDefault_4
  by_cases point : s.get .X8 = 0#64
  · rw [ite_eq_right (by simp [compared_eq, point])]
    execute_pc L.literalDefault_8 .. L.literalDefault_12
    by_cases hi : s.get .X21 = 0#64
    · rw [ite_eq_right (by simp [compared_eq, get_compared, hi])]
      execute_pc L.literalDefault_16 .. L.literalDefault_24
      let t := (compared (compared s .X8 0) .X21 0).put .X19 32768
      refine ⟨gas, compared t .X17 (t.get .X19 <<< 0), Nat.le_refl _, ?_, ?_⟩
      · exact (Frame.refl.cmp.cmp.put (by decide)).cmp
      · simp only [t, ok, point, hi, show (0#64 = (0 : Word)) = True from eq_true rfl,
          true_and, compared_ge, get_put, get_compared, ite_true, reduceCtorEq, ite_false,
          BitVec.shiftLeft_zero, decide_eq_true_eq, ite_not]
    · have off : ¬integer p ds = true := fun yes => hi (ok.mp yes).2.1
      rw [ite_eq_left (by simp [compared_eq, get_compared, hi]), ite_eq_right off]
      exact ⟨_, _, by omega, Frame.refl.cmp.cmp, rfl⟩
  · have off : ¬integer p ds = true := fun yes => point (ok.mp yes).1
    rw [ite_eq_left (by simp [compared_eq, point]), ite_eq_right off]
    exact ⟨_, _, by omega, Frame.refl.cmp, rfl⟩

theorem precision_test (h : Registers i out p ds s) (size : i ≤ 255) :
    8 ≤ s.get .X5 - s.get .X6 ↔ significant p ds > 7 := by
  have count_bound := count_le p ds
  have sig := significant_le p ds
  have len := h.size
  rw [h.digits, h.zeros, BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change 8 ≤ _ ↔ _
  omega

theorem auto_precision (h : Registers i out p ds s) (size : i ≤ 255)
    (code : s.get .X15 = widthCode (wideType wide)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.autoPrecision s = exec g pc%L.buildFloat t ∧ Frame s t [.X5, .X15] ∧
      t.get .X15 = widthCode ((expType wide).getD (auto p ds)) := by
  execute_pc L.autoPrecision .. L.autoPrecision_8
  simp only [compared_ge, get_put, ite_true, BitVec.shiftLeft_zero, Bool.not_eq_true',
    decide_eq_false_iff_not, precision_test h size]
  split
  · rename_i small
    refine ⟨_, _, by omega, rfl, (Frame.refl.put (by decide)).cmp, ?_⟩
    rw [get_compared, get_put, ite_eq_right (by decide), code, auto, ite_eq_right small]
    cases wide <;> rfl
  · rename_i large
    rw [more (step%L.autoPrecision_12 _)]
    refine ⟨gas, _, Nat.le_refl _, rfl, ?_, ?_⟩
    · keep_registers
    · rw [get_put, ite_eq_left rfl, auto, ite_eq_left (Classical.not_not.mp large)]
      cases wide <;> rfl

end GWBasic.Proofs.Interactive.Entry.Scan.Decimal
