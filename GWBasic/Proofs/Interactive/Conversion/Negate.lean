import GWBasic.Proofs.Interactive.Conversion.Warnings

/-! Flipping the sign preserves the significand. Zero stays zero, and
the single exceptional integer is promoted before returning. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open_packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

private theorem flipBits (p : Precision) (bits : Nat) (nz : bits / 2^p.width ≠ 0) :
    unpack p (bits ^^^ 2^(p.width-1)) = unpack p bits ∧
    sign p (bits ^^^ 2^(p.width-1)) = !sign p bits := by
  have high : 2^(p.width-1) / 2^p.width = 0 := by cases p <;> decide
  simp [unpack, sign, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, high,
    Nat.testBit_xor, bne, show (bits / 2^p.width == 0) = false by simpa using nz]

theorem isZero (h : Holds s v) (zero : s.get .X17 = 0) : v.negate = v := by
  cases v with
  | integer z =>
    have mag : (s.get .X17).toNat = z.toInt.natAbs := h.2.2
    rw [zero] at mag
    change 0 = z.toInt.natAbs at mag
    have eq : z = 0 := by rw [← Int16.toInt_inj]; change z.toInt = 0; omega
    subst z; decide
  | single f | double f =>
    have mag := GWBasic.Proofs.Interactive.Entry.Packed.Number.mantissa h.2
    rw [zero] at mag
    simp [unpack, Precision.width] at mag
    rw [Value.negate, ite_eq_left]
    rw [beq_iff_eq]
    first | rw [← UInt32.toNat_inj, UInt32.toNat_shiftRight]
          | rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
    split at mag <;> simp at mag <;> omega

theorem flipSign (h : Holds s v) (nz : s.get .X17 ≠ 0)
    (small : v ≠ .integer (-32768))
    (fr : Frame s t [.X0,.X23]) (sg : t.get .X23 = 1 - s.get .X23) :
    Holds t v.negate := by
  have notSign (b : Bool) : (1 : Word) - signWord b = signWord (!b) := by cases b <;> rfl
  rw [h.1, notSign] at sg
  cases v with
  | integer z =>
    have lower := z.le_toInt
    have upper := z.toInt_lt
    have ne : z ≠ -32768 := fun e => small (congrArg Value.integer e)
    have nonzero : z.toInt ≠ 0 := by
      intro hz
      apply nz
      rw [← BitVec.toNat_inj, h.2.2, hz]; rfl
    rw [Value.negate, ite_eq_right (by simpa using ne)]
    rw [ne_eq, ← Int16.toInt_inj] at ne
    change ¬ z.toInt = -32768 at ne
    have signed : (-z).toInt = -z.toInt := by
      rw [Int16.toInt_neg, Int.bmod_eq_of_le] <;> omega
    have flip : (Value.integer (-z)).negative = !(Value.integer z).negative := by
      rw [Bool.eq_iff_iff]
      simp only [Value.negative, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        Int16.lt_iff_toInt_lt, signed]
      change -z.toInt < 0 ↔ ¬z.toInt < 0
      omega
    refine ⟨by rw [flip, sg], (fr.reg _ (by decide)).trans h.2.1, ?_⟩
    rw [fr.reg _ (by decide), h.2.2, signed, Int.natAbs_neg]
  | single f =>
    have nonzero : f.bits.toNat / 2^Precision.single.width ≠ 0 := by
      intro eq
      apply nz
      rw [← BitVec.toNat_inj, GWBasic.Proofs.Interactive.Entry.Packed.Number.mantissa h.2]; simp [unpack, eq]
    obtain ⟨num, sign⟩ := flipBits _ _ nonzero
    rw [Value.negate, ite_eq_right (by rw [beq_iff_eq, ← UInt32.toNat_inj,
      UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; exact nonzero)]
    simp only [Holds, Value.negative, UInt32.toNat_xor]
    rw [show (0x800000 : UInt32).toNat = 2^(Precision.single.width-1) from rfl, num, sign]
    exact ⟨sg, GWBasic.Proofs.Interactive.Entry.Packed.Number.frame h.2 fr (by decide)⟩
  | double f =>
    have nonzero : f.bits.toNat / 2^Precision.double.width ≠ 0 := by
      intro eq
      apply nz
      rw [← BitVec.toNat_inj, GWBasic.Proofs.Interactive.Entry.Packed.Number.mantissa h.2]; simp [unpack, eq]
    obtain ⟨num, sign⟩ := flipBits _ _ nonzero
    rw [Value.negate, ite_eq_right (by rw [beq_iff_eq, ← UInt64.toNat_inj,
      UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; exact nonzero)]
    simp only [Holds, Value.negative, UInt64.toNat_xor]
    rw [show (0x80000000000000 : UInt64).toNat = 2^(Precision.double.width-1) from rfl, num, sign]
    exact ⟨sg, GWBasic.Proofs.Interactive.Entry.Packed.Number.frame h.2 fr (by decide)⟩

verify_pc L.negate .. L.negate_44

abbrev negRegs : List XReg := .X8 :: callRegs

private theorem minimum (fmt : s.get .X15 = 2) (mag : s.get .X17 = 32768)
    (sg : s.get .X23 = 0) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+354) pc%L.negate_36 s = exec g pc%L.atomEnd t ∧
      Frame s t negRegs ∧ Holds t (pack .single false (fromNat .single 32768)) := by
  let a := (s.put .X8 4).put .X30 pc%L.negate_44
  have link : Frame s a [.X8,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have code : a.get .X8 = width .single := by simp [a, get_put]; rfl
  obtain ⟨g, b, enough, run, fr⟩ := select (s := a) (v := .integer 0)
    ((link.reg _ (by decide)).trans fmt) code (gas+346)
  have prior : Frame s b [.X8,.X30] := link.trans (fr.weaken (by decide))
  obtain ⟨k, rfl⟩ := splitGas g 345
  obtain ⟨l, t, fuel, step, ft, val⟩ := promote (p := .single) (n := 32768) (neg := false)
    ((fr.reg _ (by decide)).trans code) (by rw [prior.reg _ (by decide), mag]; rfl)
    ((prior.reg _ (by decide)).trans sg) (by decide) (by decide) k
  rw [fr.ret, show CPU.returnPC a .X30 = pc%L.negate_44 by simp [CPU.returnPC, a, get_put]; rfl] at step
  obtain ⟨j, rfl⟩ := splitGas l 1
  change exec (gas+352) pc%L.convert a = exec (k+345) pc%L.promoteInteger b at run
  scan_pc L.negate_36 .. L.negate_40
  rw [run, step, more (step%L.negate_44 _)]
  exact ⟨j, t, by omega, rfl, (prior.weaken (by decide)).trans (ft.weaken (by decide)), val⟩

private theorem min_iff (h : Holds s v) :
    s.get .X15 = 2 ∧ s.get .X17 = 32768 ↔ v = .integer (-32768) := by
  rw [h.width_eq]
  cases v with
  | integer z =>
    rw [← BitVec.toNat_inj (x := s.get .X17), h.2.2]
    have := z.le_toInt
    have := z.toInt_lt
    rw [Value.integer.injEq, ← Int16.toInt_inj]
    rw [and_iff_right (by rfl)]
    change z.toInt.natAbs = 32768 ↔ z.toInt = -32768
    omega
  | single | double => simp [Value.kind, width, bytes]

theorem negate (h : Holds s v) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+363) pc%L.negate s = exec g pc%L.atomEnd t ∧
      Frame s t negRegs ∧ Holds t v.negate := by
  scan_pc L.negate .. L.negate_4
  by_cases zero : s.get .X17 = 0
  · rw [ite_eq_left (by simp [compared_eq, zero]), isZero h zero]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp, h.frame (Frame.refl (rs := [])).cmp⟩
  rw [ite_eq_right (by rw [compared_eq, beq_iff_eq]; exact zero)]
  scan_pc L.negate_8 .. L.negate_20
  simp only [get_put, get_compared, BitVec.shiftLeft_zero, ite_true, ite_false, reduceCtorEq]
  let a := compared (((compared s .X17 0).put .X0 1).put .X23 (1 - s.get .X23)) .X15 2
  have fa : Frame s a [.X0,.X23] := ((Frame.refl.cmp.put (by decide)).put (by decide)).cmp
  have sga : a.get .X23 = 1 - s.get .X23 := by simp [a, get_compared, get_put]
  change ∃ g t, _ ∧ exec (gas+357) (if !a.equal then pc%L.atomEnd else pc%L.negate_24) a = _ ∧ _
  by_cases int : s.get .X15 = 2#64
  case neg =>
    rw [ite_eq_left (by simp [a, compared_eq, get_put, get_compared, int])]
    exact ⟨_, _, by omega, rfl, fa.weaken (by decide),
      flipSign h zero (fun eq => int ((min_iff h).mpr eq).1) fa sga⟩
  rw [ite_eq_right (by simp [a, compared_eq, get_put, get_compared, int])]
  scan_pc L.negate_24 .. L.negate_32
  simp only [get_put, ite_true]
  let b := compared (a.put .X0 32768) .X17 32768
  have fb : Frame s b [.X0,.X23] := (fa.put (by decide)).cmp
  have sgb : b.get .X23 = 1 - s.get .X23 := by simp [b, get_compared, get_put, sga]
  change ∃ g t, _ ∧ exec (gas+354) (if !b.equal then pc%L.atomEnd else pc%L.negate_36) b = _ ∧ _
  by_cases min : s.get .X17 = 32768#64
  case neg =>
    rw [ite_eq_left (by simp [b, compared_eq, get_put, fa.reg .X17 (by decide), min])]
    exact ⟨_, _, by omega, rfl, fb.weaken (by decide),
      flipSign h zero (fun eq => min ((min_iff h).mpr eq).2) fb sgb⟩
  rw [ite_eq_right (by simp [b, compared_eq, get_put, fa.reg .X17 (by decide), min])]
  have eq := (min_iff h).mp ⟨int, min⟩
  subst v
  obtain ⟨g, t, fuel, step, ft, val⟩ := minimum ((fb.reg _ (by decide)).trans int)
    ((fb.reg _ (by decide)).trans min) (by rw [sgb, h.1]; rfl) gas
  exact ⟨g, t, fuel, step, (fb.weaken (by decide)).trans ft, val⟩

end Conversion
end_images

end GWBasic.Proofs.Interactive.Entry
