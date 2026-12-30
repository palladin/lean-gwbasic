import GWBasic.Proofs.Interactive.Format.Trim
import GWBasic.Proofs.Interactive.Display.Scratch

/-! Digit generation in the upper work area. This buffers the digits
while keeping the output area and the expression stack untouched. -/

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

verify_pc L.toDigits .. L.toDigits_12

structure Input (i : Nat) (cs : List Char) (s : CPU.State) : Prop where
  start : s.get .X20 = .ofNat 64 i
  stop : s.get .X21 = .ofNat 64 (i+cs.length)
  buf : bytesAt s i (glyphs cs)
  digits : Digits cs
  lo : 65472 ≤ i
  hi : i+cs.length ≤ 65504

theorem Input.frame {rs} (h : Input i cs s) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X20,.X21], r ∉ rs := by decide) : Input i cs t :=
  ⟨(fr.reg _ (keep _ (by decide))).trans h.start, (fr.reg _ (keep _ (by decide))).trans h.stop,
    h.buf.same fr.mem, h.digits, h.lo, h.hi⟩

theorem Input.limit (h : Input i cs s) : (s.get .X20 = s.get .X21) ↔ cs = [] := by
  have := h.hi
  rw [h.start, h.stop, Store.ofNat_eq (by omega) (by omega), ← List.length_eq_zero_iff]
  omega

theorem Input.byte {c : Char} (h : Input i (c :: cs) s) :
    s.read (.ofNat 64 i) = c.toNat.toUInt8 := (bytesAt.cons.mp h.buf).1

theorem digitCount (p : Precision) : 1 ≤ p.digits ∧ p.digits ≤ 16 := by cases p <;> decide

abbrev tempRegs : List XReg := [.X0,.X8,.X17,.X19,.X20,.X21,.X22,.X27]

def significant (p : Precision) (n : Nat) := trimmed (raw (p.digits-1) n)

variable {power : Int}

private theorem initDigits (cnt : s.get .X6 = .ofNat 64 p.digits) (gas : Nat) :
    ∃ t, segment (gas+4) pc%L.toDigits s = segment gas pc%L.formatDigit t ∧
      Frame s t [.X0,.X8,.X20,.X21] ∧ t.get .X21 = 65504 ∧ t.get .X20 = 65504 ∧
        t.get .X8 = .ofNat 64 (65504-p.digits) ∧ t.get .X0 = 10 := by
  scan_segment L.toDigits .. L.toDigits_12
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_put, cnt]
  cases p <;> rfl

theorem digits (d : Decimal p n power s) (gas : Nat) :
    ∃ g t i, gas ≤ g ∧ segment (gas+263) pc%L.toDigits s = segment g pc%L.testExponent_4 t ∧
      Scratch 65408 s t [.X1,.X2,.X3,.X4,.X5,.X6,.X7,.X9,.X10,.X11,.X12,.X13,.X15,.X16,
        .X23,.X24,.X28] ∧ Input i (significant p n) t ∧ significant p n ≠ [] ∧
      (significant p n).length ≤ p.digits := by
  let k := p.digits - 1
  let i := 65504 - p.digits
  have cnt := digitCount p
  have len : k+1 = p.digits := by unfold k; omega
  have start : i+k+1 = 65504 := by unfold i; omega
  have size : Sized k n := ⟨d.digits.1, by rw [len]; exact d.digits.2⟩
  have lt : n < 2^64 := by
    have := (s.get .X17).isLt
    rwa [d.value] at this
  have eq : s.get .X17 = .ofNat 64 n := by
    rw [← BitVec.toNat_inj, d.value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  obtain ⟨a, pre, fa, stop, pos, addr, ten⟩ := initDigits d.count (gas+259)
  obtain ⟨j, inGas⟩ : ∃ j, gas+259 = j+1+7*(raw k n).length+2+9*(k+1) :=
    ⟨gas+259-(3+16*(k+1)), by rw [(raw_spec size).2]; omega⟩
  obtain ⟨b, gen, wr, idx⟩ := generate size ((fa.reg _ (by decide)).trans eq) lt ten
    (by rw [start]; exact pos) addr (by omega) (j+1+7*(raw k n).length)
  have last : b.get .X21 = .ofNat 64 (i+(raw k n).length) := by
    rw [wr.reg _ (by decide), stop, (raw_spec size).2, ← Nat.add_assoc, start]; rfl
  have fit : i+(raw k n).length ≤ 65504 := by rw [(raw_spec size).2]; omega
  have room : i+(glyphs (raw k n)).length ≤ 65536 := by rw [glyphs_length]; omega
  have data := wr.bytes room
  have nz := raw_nonzero size
  obtain ⟨g, t, fuel, finish, ft, endAt⟩ := trim (raw_spec size).1 nz last idx (by omega) data j
  have sub := trim_sub (raw k n)
  have hlen := sub.length_le
  have saved : Writes s t i (glyphs (raw k n)) tempRegs :=
    ((wr.weaken (by decide)).before (fa.weaken (by decide))).after (ft.weaken (by decide))
  have rawLen := (raw_spec size).2
  have buf : bytesAt t i (glyphs (trimmed (raw k n))) := by
    have initial := (List.takeWhile_append_dropWhile (p := (· == '0')) (l := (raw k n).reverse))
    have same := congrArg List.reverse initial
    rw [List.reverse_append, List.reverse_reverse] at same
    have all := data.same ft.mem
    conv at all => arg 3; arg 1; rw [← same]
    rw [glyphs_append, bytesAt.append] at all
    exact all.1
  refine ⟨g, t, i, by omega, ?_, Scratch.writes saved (by omega) room,
    ⟨(ft.reg _ (by decide)).trans idx, endAt, buf, (raw_spec size).1.sub sub.subset, by omega, ?_⟩,
    trimmed_nonempty nz, by unfold significant; exact Nat.le_trans hlen (by omega)⟩
  · rw [pre, inGas, gen, finish]
  · change i+(trimmed (raw k n)).length ≤ 65504
    omega

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
