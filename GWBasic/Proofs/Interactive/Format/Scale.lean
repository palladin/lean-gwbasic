import GWBasic.Proofs.Interactive.Format.Constants

/-! Composition of both scale loops. Only the path with no division
can require the full multiplication budget. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

verify_pc L.upperDone
verify_pc L.lowerDone .. L.lowerDone_20

abbrev scaleRegs : List XReg := .X6 :: .X8 :: loopRegs

theorem roundCall (regs : Number p x s) (h : Normal p x.m) (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+28) pc%L.roundDisplay (s.put .X30 pc.toUInt64.toBitVec) = segment g pc t ∧
      Frame s t (.X30 :: mathRegs) ∧ Number p (x.rounded p false) t := by
  let a := s.put .X30 pc.toUInt64.toBitVec
  have link : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, lo, fr, next, run⟩ := Rounding.round (regs.frame link) h false gas
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]] at run
  exact ⟨g, t, lo, run, (link.weaken (by decide)).trans (fr.weaken (by decide)), next⟩

def scaled (p : Precision) (x : Magnitude) :=
  let (y, a) := scaleDown p (upper p) 56 x (p.digits - 1)
  scaleUp p (lower p) 56 (y.rounded p false) a

set_option maxHeartbeats 600000 in
theorem scaling (regs : Number p x s) (h : Normal p x.m) (pos : 0 < x.e) (bound : x.e ≤ 255)
    (gas : Nat) :
    let (z, b) := scaled p x
    ∃ g t, gas ≤ g ∧ segment (gas+1920) pc%L.format_16 s = segment g pc%L.lowerDone t ∧ Frame s t scaleRegs ∧
      Number p z t ∧ t.get .X16 = bias b ∧ Bounded p z ∧
      -56 ≤ b ∧ b ≤ 50 ∧ greater (lower p) z = false := by
  obtain ⟨i, a, fi, init, fa, test, count⟩ := initUpper regs.code (gas+1908)
  obtain ⟨j, c, fj, first, fc, num, val, ok, lo, hi, easy⟩ :=
    down 56 35 (regs.frame fa) test count h pos bound (by decide) (by omega)
      (reserve := gas+900) (gas := i) (by omega)
  obtain ⟨j', rfl⟩ := splitGas j 29
  let y := (scaleDown p (upper p) 56 x (p.digits - 1)).1
  obtain ⟨l, d, fl, rounded, fd, num'⟩ := roundCall num ok.1 pc%L.upperDone_4 j'
  have cut : segment (j'+29) pc%L.upperDone c = segment l pc%L.upperDone_4 d := by rw [internal (step%L.upperDone _)]; exact rounded
  obtain ⟨l', rfl⟩ := splitGas l 11
  obtain ⟨m, e, fm, lowerInit, fe, bot⟩ := initLower num'.code l'
  have val' := ((fe.reg .X16 (by decide)).trans (fd.reg _ (by decide))).trans val
  have ok' := ok.round.1
  let k := if y.e < 148 then 56 else 10
  have room : k ≤ 56 ∧ gas + 33*k+5 ≤ m ∧
      716 ≤ score p (y.rounded p false) + 13*(k : Int) := by
    have min := (score_bounds (x := y.rounded p false) ok'.1).1
    have start : 0 < y.e := ok.2.1
    have inc := (Rounding.rounded_normal (x := y) ok.1 false).2.1
    unfold k
    split
    · rename_i small
      have := easy small
      omega
    · omega
  obtain ⟨g, t, fuel, last, ft, number, value, good, low, high, stop⟩ :=
    up 56 k (num'.frame fe) bot val' ok' room.1 room.2.2 room.2.1
  have size : 1 ≤ (p.digits : Int) ∧ (p.digits : Int) ≤ 16 := by cases p <;> decide
  refine ⟨g, t, fuel, init.trans (first.trans (cut.trans (lowerInit.trans last))),
    ?_, number, value, good, by omega, by omega, stop⟩
  exact (fa.weaken (by decide)).trans ((fc.weaken (by decide)).trans
    ((fd.weaken (by decide)).trans ((fe.weaken (by decide)).trans (ft.weaken (by decide)))))

end Format
end_images

namespace Format

open GWBasic.AArch64 Spec.MBF
variable {p : Precision} {s : CPU.State}

abbrev extra : Nat := 0

private theorem toDigits (code : s.get .X15 = widthCode p) (_ordinary : s.get .X7 ≠ 2) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+4) pc%L.lowerDone_8 s = segment g pc%L.toDigits t ∧
      Frame s t [.X6] ∧ t.get .X6 = .ofNat 64 p.digits := by
  segment_pc L.lowerDone_8 .. L.lowerDone_16
  cases p with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, get_put, code, widthCode])]
    refine ⟨_, _, by omega, rfl, (Frame.refl.put (by decide)).cmp, ?_⟩
    simp [get_put, get_compared, Precision.digits]
  | double =>
    rw [ite_eq_right (by simp [compared_eq, get_put, code, widthCode]), internal (step%L.lowerDone_20 _)]
    refine ⟨_, _, by omega, rfl, (Frame.refl.put (by decide) |>.cmp).put (by decide), ?_⟩
    simp [get_put, Precision.digits]

end Format

namespace Scan.Extended.Format

open GWBasic.AArch64 Spec.MBF
variable {p : Precision} {s : CPU.State}

/-- The text formatter tests for PRINT USING before making digits. -/
abbrev extra : Nat := 2

verify_text L.lowerDone_24 .. L.lowerDone_28

private theorem toDigits (code : s.get .X15 = widthCode p) (ordinary : s.get .X7 ≠ 2) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+6) textpc%L.lowerDone_8 s = segment g textpc%L.toDigits t ∧
      Frame s t [.X6] ∧ t.get .X6 = .ofNat 64 p.digits := by
  scan_segment L.lowerDone_8 .. L.lowerDone_12
  rw [compared_eq,ite_eq_right (by simp; exact ordinary)]
  scan_segment L.lowerDone_16 .. L.lowerDone_24
  cases p with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, get_put, get_compared, code, widthCode])]
    refine ⟨_, _, by omega, rfl, (Frame.refl.cmp.put (by decide)).cmp, ?_⟩
    simp [get_put, get_compared, Precision.digits]
  | double =>
    rw [ite_eq_right (by simp [compared_eq, get_put, get_compared, code, widthCode]), internal (textstep%L.lowerDone_28 _)]
    refine ⟨_, _, by omega, rfl, (Frame.refl.cmp.put (by decide) |>.cmp).put (by decide), ?_⟩
    simp [get_put, Precision.digits]

end Scan.Extended.Format

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

structure Decimal (p : Precision) (n : Nat) (power : Int) (s : CPU.State) : Prop where
  count : s.get .X6 = .ofNat 64 p.digits
  exp : s.get .X16 = bias power
  value : (s.get .X17).toNat = n
  lo : -56 ≤ power
  hi : power ≤ 50
  digits : 10^(p.digits - 1) ≤ n ∧ n ≤ 10^p.digits

set_option maxHeartbeats 600000 in
theorem scale (regs : Number p x s) (h : Normal p x.m) (pos : 0 < x.e) (bound : x.e ≤ 255)
    (ordinary : s.get .X7 ≠ 2) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+extra+2029) pc%L.format_16 s = segment g pc%L.toDigits t ∧ Frame s t scaleRegs ∧
      Decimal p (decimalDigits p x).1 (decimalDigits p x).2 t := by
  obtain ⟨i, a, fi, init, fa, num, val, ok, lo, hi, stop⟩ := scaling regs h pos bound (gas+extra+109)
  let z := (scaled p x).1
  have final : Ready p (z.rounded p false) := ready ok stop
  obtain ⟨i', rfl⟩ := splitGas i 29
  obtain ⟨j, b, fj, rounded, fb, num'⟩ := roundCall num ok.1 pc%L.lowerDone_4 i'
  have cut : segment (i'+29) pc%L.lowerDone a = segment j pc%L.lowerDone_4 b := by rw [internal (step%L.lowerDone _)]; exact rounded
  let q := shifts p (z.rounded p false)
  have shifts : q ≤ 13 := final.count.2
  obtain ⟨k, rfl⟩ : ∃ k, j = k+5*q+10+1 := ⟨j-(5*q+11), by omega⟩
  have link : Frame b (b.put .X30 pc%L.lowerDone_8) [.X30] := Frame.refl.put (by decide)
  have limits := limits p
  have range := final.range
  obtain ⟨l, c, fl, near, fc, value⟩ := nearest (x := z.rounded p false) (num'.frame link)
    (by omega) (by omega) k
  rw [show CPU.returnPC (b.put .X30 pc%L.lowerDone_8) .X30 = pc%L.lowerDone_8 by
    rw [CPU.returnPC, get_put, ite_eq_left rfl]; rfl] at near
  have mode : c.get .X7 ≠ 2 := by
    rw [fc.reg _ (by decide),link.reg _ (by decide),fb.reg _ (by decide),fa.reg _ (by decide)]
    exact ordinary
  obtain ⟨l', rfl⟩ := splitGas l (extra+4)
  obtain ⟨g, t, fuel, last, ft, count⟩ := toDigits
    ((fc.reg _ (by decide)).trans ((link.reg _ (by decide)).trans num'.code)) mode l'
  have fr : Frame a t scaleRegs := (fb.weaken (by decide)).trans
    ((link.weaken (by decide)).trans ((fc.weaken (by decide)).trans (ft.weaken (by decide))))
  refine ⟨g, t, by omega, ?_, fa.trans fr, count, ?_, ?_, lo, hi, final.digits⟩
  · rw [init, cut, internal (step%L.lowerDone_4 _), near, last]
  · have same := (ft.reg .X16 (by decide)).trans ((fc.reg _ (by decide)).trans
      ((link.reg _ (by decide)).trans (fb.reg _ (by decide))))
    exact same.trans val
  · rw [ft.reg _ (by decide)]
    exact value

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
