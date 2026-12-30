import GWBasic.Proofs.Interactive.Decimal.Power

/-! Suffix dispatch, including the exception for ELSE and EQV.
After an E the machine inspects the next byte without consuming it. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

decimal_images

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

open Spec.Tokenizer (Suffix suffix exponent)
variable {tail : List UInt8}

inductive Marker where
  | plain | percent | force (wide : Bool) | exp (wide : Bool)

def marker (b : UInt8) : Marker :=
  let c := char b
  if c == '%' then .percent
  else if c == '!' then .force false
  else if c == '#' then .force true
  else if c.toUpper == 'E' then .exp false
  else if c.toUpper == 'D' then .exp true
  else .plain

def blocked (xs : List UInt8) := (chars xs).head?.any (fun c => ['L', 'Q'].contains c.toUpper)

def wideType (wide : Bool) : Spec.MBF.Precision := if wide then .double else .single
def expType (wide : Bool) : Option Spec.MBF.Precision := if wide then some .double else none

def Marker.result (xs tail : List UInt8) : Marker → Suffix × List Char
  | .plain => ({}, chars xs)
  | .percent => ({}, chars tail)
  | .force wide => ({ force := some (wideType wide) }, chars tail)
  | .exp wide =>
    if !wide && blocked tail then ({}, chars xs)
    else
      let (z, rest) := exponent (chars tail)
      ({power := z, exp := true, force := expType wide}, rest)

theorem marker_source (parts : afterSpaces xs = b :: tail) :
    suffix (chars xs) = (marker b).result xs tail := by
  unfold suffix
  rw [chars_spaces, parts]
  rw [show chars (b :: tail) = char b :: chars tail from rfl]
  unfold marker
  by_cases pct : char b = '%'
  · simp [pct, Marker.result]
  by_cases single : char b = '!'
  · simp [single, Marker.result, wideType]
  by_cases double : char b = '#'
  · simp [double, Marker.result, wideType]
  by_cases e : (char b).toUpper = 'E'
  · simp [pct, single, double, e, Marker.result, blocked, expType]
  by_cases d : (char b).toUpper = 'D'
  · simp [pct, single, double, d, Marker.result, expType]
  · simp [pct, single, double, e, d, Marker.result]

def Marker.pc : Marker → Int64
  | .plain => pc%L.literalDefault
  | .percent => pc%L.literalSuffix_64
  | .force false => pc%L.forcePrecision
  | .force true => pc%L.forceDouble
  | .exp false => pc%L.exponentE
  | .exp true => pc%L.exponentD

private def suffixCases : List Test.Case :=
  [⟨.eq, 33, pc%L.forcePrecision⟩, ⟨.eq, 35, pc%L.forceDouble⟩, ⟨.eq, 69, pc%L.exponentE⟩, ⟨.eq, 101, pc%L.exponentE⟩,
   ⟨.eq, 68, pc%L.exponentD⟩, ⟨.eq, 100, pc%L.exponentD⟩, ⟨.ne, 37, pc%L.literalDefault⟩]

private theorem table : Test.Chain .X1 pc%L.literalSuffix_64 pc%L.literalSuffix_8 suffixCases := by
  scan_chain L.literalSuffix_8 to L.literalSuffix_64

theorem dispatch_suffix (val : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [.X15, .X16] ∧ t.get .X15 = 4 ∧ t.get .X16 = 1024 ∧
      exec (gas+16) pc%L.literalSuffix s = exec g (marker b).pc t := by
  have spec : ∀ c : UInt8, Test.select pc%L.literalSuffix_64 (CPU.widen c) suffixCases = (marker c).pc := by
    decide +kernel
  scan_pc L.literalSuffix .. L.literalSuffix_4
  let a := (s.put .X16 1024).put .X15 4
  obtain ⟨g, t, enough, fr, run⟩ := table.run a gas
  have eq : a.get .X1 = CPU.widen b := by simp [a, get_put, val]
  rw [eq, spec] at run
  have fa : Frame s a [.X15, .X16] := (Frame.refl.put (by decide)).put (by decide)
  refine ⟨g, t, enough, fa.trans (fr.weaken (by decide)), ?_, ?_, run⟩
  all_goals rw [fr.reg _ (by decide)]; simp [a, get_put]

theorem Gap.frame {rs : List XReg} (gap : Gap w n i xs out target s)
    (fr : Frame s t rs) (fixed : ∀ r ∈ stable, r ∉ rs := by decide)
    (keep : XReg.X4 ∉ rs := by decide) (byte : XReg.X1 ∉ rs := by decide) :
    Gap w n i xs out target t :=
  ⟨reset_keep gap.saved fr fixed keep, tape_frame gap.look fr fixed,
   (fr.reg _ byte).trans gap.val⟩

private def following : List Test.Case :=
  [⟨.eq, 76, pc%L.literalDefault⟩, ⟨.eq, 108, pc%L.literalDefault⟩, ⟨.eq, 81, pc%L.literalDefault⟩, ⟨.eq, 113, pc%L.literalDefault⟩]

private theorem boundary : Test.Chain .X19 pc%L.exponentE_44 pc%L.exponentE_12 following := by
  scan_chain L.exponentE_12 to L.exponentE_44

private theorem boundary_spec (xs : List UInt8) :
    Test.select pc%L.exponentE_44 (CPU.widen (xs.headD 0)) following =
      if blocked xs then pc%L.literalDefault else pc%L.exponentE_44 := by
  cases xs with
  | nil => rfl
  | cons b tail =>
    have spec : ∀ c : UInt8, Test.select pc%L.exponentE_44 (CPU.widen c) following =
        if ['L', 'Q'].contains (char c).toUpper then pc%L.literalDefault else pc%L.exponentE_44 := by decide +kernel
    exact spec b

theorem check_e (h : Tape w n i (b :: xs) out target s) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [.X19, .X27] ∧
      exec (gas+12) pc%L.exponentE s = exec g (if blocked xs then pc%L.literalDefault else pc%L.exponentStart) t := by
  let a := BitVec.ofNat 64 (i+1)
  have read : s.read a = xs.headD 0 := h.advance.here.2
  have pos : s.get .X2 + 1 = a := by rw [h.source]; exact (BitVec.ofNat_add i 1).symm
  have small : mask a = a := h.advance.here.1
  scan_pc L.exponentE .. L.exponentE_8
  rw [pos, get_put, ite_eq_left rfl, small, get_put, ite_eq_left rfl, read_put, read_put, read]
  let t := ((s.put .X19 a).put .X27 a).put .X19 (CPU.widen (xs.headD 0))
  have fr : Frame s t [.X19, .X27] :=
    ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  have val : t.get .X19 = CPU.widen (xs.headD 0) := by simp [t, get_put]
  obtain ⟨g, u, enough, kept, run⟩ := boundary.run t (gas+1)
  have fu : Frame s u [.X19, .X27] :=
    fr.trans (kept.weaken (by decide))
  rw [val, boundary_spec] at run
  obtain ⟨k, rfl⟩ := splitGas g 1
  cases eq : blocked xs <;> rw [eq] at run
  · rw [ite_eq_right (by decide), more (step%L.exponentE_44 _)] at run
    exact ⟨k, u, by omega, fu, run⟩
  · exact ⟨k+1, u, by omega, fu, run⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
