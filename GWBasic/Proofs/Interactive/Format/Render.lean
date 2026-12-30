import GWBasic.Proofs.Interactive.Format.Output
import GWBasic.Proofs.Interactive.Packed.Scalar

/-! Full floating-point formatter, through the return to LIST or
PRINT. It preserves the statement cursor, sign and scale code. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

open Display (Printable digit)
variable {n k i : Nat} {cs : List Char}

variable {a : Nat} {b : UInt8} {bs : List UInt8} {rs : List XReg}

variable {power : Int} {listing whole : Bool}

verify_pc L.format .. L.format_12
verify_pc L.formatZero .. L.formatZero_4

abbrev saved : List XReg := [.X1,.X2,.X4,.X5,.X9,.X10,.X11,.X12,.X13,.X15,.X23,.X24]
abbrev live : List XReg := .X28 :: saved

private theorem zero (code : s.get .X15 = widthCode p) (mode : s.get .X7 = bit listing)
    (flag : s.get .X3 = 1) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+16) pc%L.formatZero s = segment g pc%L.formatDone t ∧
      Scratch 65408 s t live ∧ Output listing ("0" ++ suffix p listing true) t := by
  let r := (s.put .X19 65408).put .X0 48
  have fr : Frame s r [.X0,.X19] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨u, put, wr⟩ := emit9220 (s := r) (a := 65408) (b := 48)
    (by simp [r, get_put]) (by decide) (by unfold r; rw [get_put, ite_eq_left rfl]; rfl) (gas+11)
  have w : Wrote s u 65408 (encoded "0") layoutRegs :=
    (wr.weaken (by decide)).before (fr.weaken (by decide))
  have txt : Text "0" true 17 := by
    constructor <;> first | rfl | unfold Printable; decide | decide
  obtain ⟨g, t, fuel, tail, write, out⟩ := finishFixed txt w
    ((wr.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans flag)) code mode gas
  refine ⟨g, t, fuel, ?_, Scratch.writes write.toWrites (by decide) (by have := out.bound; omega), out⟩
  scan_segment L.formatZero .. L.formatZero_4
  exact put.trans tail

private theorem compose (d : Decimal p n power s) (mode : s.get .X7 = bit listing)
    (code : s.get .X15 = widthCode p) (flag : s.get .X3 = 1) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+626) pc%L.toDigits s = segment g pc%L.formatDone t ∧
      Scratch 65408 s t live ∧ Output listing (layout p power listing (significant p n)) t := by
  obtain ⟨g, u, i, fuel, gen, savedRegs, input, ne, len⟩ := digits d (gas+363)
  obtain ⟨k, rfl⟩ := splitGas g 12
  obtain ⟨l, v, room, test, fr, pos, val⟩ := select input
    ((savedRegs.reg _ (by decide)).trans d.count) ((savedRegs.reg _ (by decide)).trans d.exp)
    d.lo d.hi k
  obtain ⟨j, rfl⟩ := splitGas l 351
  have lo := d.lo
  have hi := d.hi
  obtain ⟨m, t, enough, run, wr, result⟩ := writeLayout (input.frame fr) ne len
    ((fr.reg _ (by decide)).trans ((savedRegs.reg _ (by decide)).trans code)) pos val
    (by omega) ((fr.reg _ (by decide)).trans ((savedRegs.reg _ (by decide)).trans flag))
    ((fr.reg _ (by decide)).trans ((savedRegs.reg _ (by decide)).trans mode)) j
  have bound := result.bound
  exact ⟨m, t, by omega, gen.trans (test.trans run),
    (savedRegs.weaken (Nat.le_refl _) (by decide)).trans
      ((Scratch.frame fr).trans (Scratch.writes wr.toWrites (by decide) (by omega))), result⟩

private theorem nonzero {bits : Nat} (regs : Number p (unpack p bits) s)
    (ok : Normal p (unpack p bits).m) (lo : 0 < (unpack p bits).e) (hi : (unpack p bits).e ≤ 255)
    (mode : s.get .X7 = bit listing) (flag : s.get .X3 = 1) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+extra+2655) pc%L.format_16 s = segment g pc%L.formatDone t ∧
      Scratch 65408 s t live ∧ Output listing (render p bits listing) t := by
  obtain ⟨g, u, fuel, init, fr, d⟩ := scale regs ok lo hi (by rw [mode]; cases listing <;> decide) (gas+626)
  rw [show gas+626+extra+2029 = gas+extra+2655 by omega] at init
  obtain ⟨k, rfl⟩ := splitGas g 626
  obtain ⟨l, t, enough, run, wr, result⟩ := compose d ((fr.reg _ (by decide)).trans mode)
    ((fr.reg _ (by decide)).trans regs.code) ((fr.reg _ (by decide)).trans flag) k
  refine ⟨l, t, by omega, init.trans run, (Scratch.frame fr).trans wr, ?_⟩
  rw [render_nonzero ok.nonzero d]
  exact result

theorem format {bits : Nat} (regs : Number p (unpack p bits) s) (fit : bits < 2^(p.width+8))
    (mode : s.get .X7 = bit listing) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+extra+2662) pc%L.format s = segment g (CPU.returnPC s .X30) t ∧
      Scratch 65408 s t saved ∧ Output listing (render p bits listing) t ∧
        t.get .X6 = .ofNat 64 (encoded (render p bits listing)).length := by
  let r := compared ((s.put .X28 (s.get .X30)).put .X3 1) .X14 0
  have fr : Frame s r [.X28,.X3] := by unfold r; keep_registers
  have flag : r.get .X3 = 1 := by simp [r, get_compared, get_put]
  have pre : segment (gas+extra+2662) pc%L.format s =
      segment (gas+extra+2658) (if s.get .X14 = 0 then pc%L.formatZero else pc%L.format_16) r := by
    scan_segment L.format .. L.format_12
    simp [r, compared_eq, get_put]
  have body : ∃ g u, gas+3 ≤ g ∧ segment (gas+extra+2662) pc%L.format s = segment g pc%L.formatDone u ∧
      Scratch 65408 r u live ∧ Output listing (render p bits listing) u := by
    rw [pre]
    rcases Packed.storable_unpack p bits fit with eq | ⟨norm, pos, hi⟩
    · have off : s.get .X14 = 0 := by rw [regs.exponent, eq]; rfl
      rw [ite_eq_left off, render_zero (show (unpack p bits).m = 0 by rw [eq])]
      obtain ⟨g, t, fuel, run, wr, result⟩ := zero ((fr.reg _ (by decide)).trans regs.code)
        ((fr.reg _ (by decide)).trans mode) flag (gas+extra+2642)
      exact ⟨g, t, by omega, run, wr, result⟩
    · have on' : s.get .X14 ≠ 0 := by
        have := exponent_nat regs (by omega) hi
        intro eq
        rw [eq] at this
        change 0 = _ at this
        omega
      rw [ite_eq_right on']
      rw [show gas+extra+2658 = gas+3+extra+2655 by omega]
      exact nonzero (regs.frame fr) norm pos hi ((fr.reg _ (by decide)).trans mode) flag (gas+3)
  obtain ⟨g, u, fuel, run, wr, out⟩ := body
  obtain ⟨k, rfl⟩ := splitGas g 3
  obtain ⟨t, finish, ft, count⟩ := done out.endAt k
  have ret : CPU.returnPC u .X28 = CPU.returnPC s .X30 := by
    rw [CPU.returnPC, CPU.returnPC, wr.reg _ (by decide)]
    simp [r, get_compared, get_put]
  rw [ret] at finish
  exact ⟨k, t, by omega, run.trans finish, (Scratch.frame fr).trans
    ((wr.weaken (Nat.le_refl _) (by decide)).trans (Scratch.frame ft)), out.frame ft, count⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
