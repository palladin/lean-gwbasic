import GWBasic.Proofs.Interactive.Packed.Round
import GWBasic.Proofs.Interactive.Conversion.Widen

/-! Narrowing keeps the discarded low byte until ties-to-even
rounding. A carry past 255 survives until the caller prints the
recoverable overflow warning. -/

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

verify_pc L.narrowSingle .. L.narrowSingle_12

def cut (x : Magnitude) : Magnitude := ⟨x.m / 2^32, x.e⟩

theorem cut_valid (h : Storable .double x) : Storable .single (cut x) := by
  rcases h with rfl | ⟨norm, pos, hi⟩
  · exact .inl rfl
  · exact .inr ⟨by simp [Normal, Precision.width, cut] at norm ⊢; omega, pos, hi⟩

private theorem roundAligned (ok : Normal .single x.m) :
    (x.rounded .single true).m % 256 = 0 := by
  rw [Rounding.rounded_spec]
  cases Rounding.up true x.m <;> simp [Normal, Precision.width] at ok ⊢ <;>
    split <;> simp <;> omega

private theorem reduce (regs : Number .double x s) (dest : s.get .X8 = 4) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.convert_24 s = exec gas pc%L.roundStorage t ∧
      Frame s t [.X0,.X15,.X17,.X20] ∧ Number .single (cut x) t := by
  scan_pc L.convert_24 .. L.convert_36
  rw [ite_eq_left (by simp [compared_eq, get_put, dest])]
  scan_pc L.narrowSingle .. L.narrowSingle_12
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · keep_registers
  · simp [get_put, get_compared, dest, widthCode]
  · simp [get_put, get_compared, cut, regs.exponent]
  · simp [get_put, get_compared, BitVec.toNat_udiv, regs.mantissa, cut]

private theorem afterRound {f : Spec.MBF64} (s : CPU.State)
    (regs : Number .single ((cut (unpack .double f.bits.toNat)).rounded .single true) s)
    (sg : s.get .X23 = signWord (Value.double f).negative) :
    Stage s ((Value.double f).coerceTo .single) := by
  let y := cut (unpack .double f.bits.toNat)
  let z := y.rounded .single true
  have valid : Storable .single y := cut_valid (storable_unpack _ _ f.bits.toNat_lt)
  have signZero : y.m = 0 → (Value.double f).negative = false := by
    intro eq
    rcases storable_unpack .double f.bits.toNat f.bits.toNat_lt with zero | ⟨norm, _⟩
    · exact sign_zero (by rw [zero])
    · change (unpack .double f.bits.toNat).m / 2^32 = 0 at eq
      simp [Normal, Precision.width] at norm
      omega
  have norm : Storable .single z ∨
      Normal .single z.m ∧ z.e = 256 := by
    rcases valid with zero | ⟨ok, pos, hi⟩
    · left; left; unfold z; rw [zero]; rfl
    · obtain ⟨good, lo, bound⟩ := Rounding.rounded_normal (x := y) ok true
      change Normal .single z.m at good
      change y.e ≤ z.e at lo
      change z.e ≤ y.e+1 at bound
      by_cases over : z.e > 255
      · exact .inr ⟨good, by omega⟩
      · exact .inl (.inr ⟨good, by omega, by omega⟩)
  have cv : (Value.double f).convert .single =
      if z.e > 255 then none else some (pack .single (Value.double f).negative z) := rfl
  rw [Value.coerceTo, cv]
  rcases norm with validZ | ⟨ok, exp⟩
  · have hi : ¬z.e > 255 := by
      rcases validZ with zero | ⟨_,_,hi⟩
      · rw [zero]; decide
      · omega
    rw [ite_eq_right hi]
    apply GWBasic.Proofs.Interactive.Entry.Conversion.Stage.ordinary
    refine packHolds regs validZ ?_ ?_ sg
    · rcases valid with zero | ⟨ok, _⟩
      · change z.m % 256 = 0
        unfold z
        rw [zero]; rfl
      · exact roundAligned (x := y) ok
    · intro hz
      apply signZero
      rcases valid with zero | ⟨ok, _⟩
      · rw [zero]
      · exact False.elim ((Rounding.rounded_normal (x := y) ok true).1.nonzero hz)
  · rw [ite_eq_left (by omega)]
    have exp' : s.get .X14 = 256 := by
      rw [regs.exponent]; change BitVec.ofInt 64 z.e = 256; rw [exp]; rfl
    exact .carry ⟨regs.code, exp', fun eq => ok.nonzero (regs.mantissa.symm.trans
      (by rw [eq]; rfl)), sg⟩

theorem narrow {f : Spec.MBF64} (val : Holds s (.double f)) (dest : s.get .X8 = 4) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+36) pc%L.convert_24 s = exec g (CPU.returnPC s .X30) t ∧
      Frame s t regs ∧ Stage t ((Value.double f).coerceTo .single) := by
  obtain ⟨u, run, fr, number⟩ := reduce val.2 dest (gas+28)
  have valid := cut_valid (storable_unpack .double f.bits.toNat f.bits.toNat_lt)
  have norm : Normal .single (cut (unpack .double f.bits.toNat)).m ∨
      cut (unpack .double f.bits.toNat) = ⟨0,0⟩ :=
    valid.elim Or.inr (fun h => Or.inl h.1)
  obtain ⟨g, t, fuel, ft, next, rounded⟩ := Rounding.roundAll number norm true gas
  rw [fr.ret] at rounded
  exact ⟨g, t, fuel, run.trans (segment_exec rounded),
    (fr.weaken (by decide)).trans (ft.weaken (by decide)), afterRound _ next
      ((ft.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans val.1))⟩

end Conversion
end_images

end GWBasic.Proofs.Interactive.Entry
