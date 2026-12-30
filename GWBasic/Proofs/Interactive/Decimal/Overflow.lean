import GWBasic.Proofs.Interactive.Decimal.ValReturn
import GWBasic.Proofs.Interactive.Packed.Round
import GWBasic.Proofs.Text.Warning

/-! Literal overflow emits exactly one warning before the largest
finite MBF value is stored. Underflow stores zero silently. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

decimal_images

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
open GWBasic.Proofs.Interactive.Entry.Packed (Number Normal Storable)

variable {w : Environment} {n i gas reserve : Nat} {xs out : List UInt8}
  {s t : CPU.State} {prec : Precision} {x : Magnitude}

structure Sink (w : Environment) (n i : Nat) (xs out : List UInt8)
    (prec : Precision) (s : CPU.State) : Prop where
  tape : Tape w n i xs out false s
  code : s.get .X15 = widthCode prec
  sign : s.get .X23 = 0
  room : out.length + 9 + 9*xs.length ≤ 4095

def protectedRegs : List XReg := [.X15, .X23]

theorem Sink.frame {rs : List XReg} (sink : Sink w n i xs out prec s)
    (fr : Frame s t rs) (fixed : ∀ r ∈ stable, r ∉ rs := by decide)
    (keep : ∀ r ∈ protectedRegs, r ∉ rs := by decide) : Sink w n i xs out prec t :=
  ⟨tape_frame sink.tape fr fixed, (fr.reg _ (keep _ (by decide))).trans sink.code,
    (fr.reg _ (keep _ (by decide))).trans sink.sign, sink.room⟩

theorem Sink.cmp (sink : Sink w n i xs out prec s) (r v) :
    Sink w n i xs out prec (compared s r v) :=
  ⟨sink.tape.cmp r v, sink.code, sink.sign, sink.room⟩

theorem Sink.store (sink : Sink w n i xs out prec s) (regs : Number prec x s)
    (ok : Storable prec x) (aligned : x.m % 256 = 0) (fuel : reserve + 4 + allowance xs + 90 ≤ gas) :
    Written w n out xs reserve (Spec.MBF.pack prec false x, false) (exec gas pc%L.storeLiteral s) :=
  store_float sink.tape regs ok sink.sign sink.room aligned fuel

def maximum (prec : Precision) : Magnitude := ⟨(2^prec.width-1)*256, 255⟩

theorem maximum_normal (prec : Precision) : Storable prec (maximum prec) := by
  cases prec <;> unfold Storable Normal maximum <;> decide +kernel

private theorem saturate (code : s.get .X15 = widthCode prec) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) pc%L.literalOverflow_84 s = exec g pc%L.storeLiteral t ∧
      Frame s t [.X14, .X17, .X0] ∧ Number prec (maximum prec) t := by
  scan_pc L.literalOverflow_84 .. L.literalOverflow_96
  cases prec with
  | single =>
    rw [ite_eq_right (by simp [compared_eq, get_put, code, widthCode])]
    scan_pc L.literalOverflow_100 .. L.saturate_4
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [get_put, get_compared, code, widthCode, maximum, Precision.width]
  | double =>
    rw [ite_eq_left (by simp [compared_eq, get_put, code, widthCode])]
    scan_pc L.saturate .. L.saturate_4
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [get_put, get_compared, code, widthCode, maximum, Precision.width]

theorem overflow (sink : Sink w n i xs out prec s)
    (fuel : reserve + 4 + allowance xs + 128 ≤ gas) :
    Written w n out xs reserve (Spec.MBF.largest prec false, true) (exec gas pc%L.literalOverflow s) := by
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+8+30 := ⟨gas-38, by omega⟩
  obtain ⟨t, fr, run⟩ := overflow_message.frame s (k+8)
  have reset : Sink (afterWarning w true) n i xs out prec (t.put .X13 0) :=
    ⟨clearColumn (sink.frame fr).tape,by simp [get_put,(sink.frame fr).code],
      by simp [get_put,(sink.frame fr).sign],sink.room⟩
  obtain ⟨g, u, enough, go, fu, regs⟩ := saturate reset.code k
  obtain ⟨rest, reached, eq⟩ := (reset.frame fu).store (gas := g) (reserve := reserve)
    regs (maximum_normal prec) (by cases prec <;> decide +kernel) (by omega)
  change exec (k+8+30) pc%L.literalOverflow s = warning (exec (k+8) pc%L.literalOverflow_80 t) at run
  change exec g pc%L.storeLiteral u = rest at eq
  have clear : exec (k+8) pc%L.literalOverflow_80 t = exec (k+7) pc%L.literalOverflow_84 (t.put .X13 0) :=
    more (step%L.literalOverflow_80 t)
  exact ⟨rest, reached, run.trans (congrArg warning (clear.trans (go.trans eq)))⟩

theorem underflow (sink : Sink w n i xs out prec s)
    (fuel : reserve + 4 + allowance xs + 92 ≤ gas) :
    Written w n out xs reserve (Spec.MBF.pack prec false ⟨0, 0⟩, false) (exec gas pc%L.literalUnderflow s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 2
  scan_pc L.literalUnderflow .. L.literalUnderflow_4
  have fr : Frame s ((s.put .X14 0).put .X17 0) [.X14, .X17] :=
    (Frame.refl.put (by decide)).put (by decide)
  apply (sink.frame fr).store _ (Or.inl rfl) rfl (by omega)
  refine ⟨(sink.frame fr).code, ?_, ?_⟩
  all_goals simp [get_put]

def finishValue (prec : Precision) (raw : Magnitude) :=
  let x := raw.rounded prec true
  if raw.e ≤ 0 then (Spec.MBF.pack prec false ⟨0, 0⟩, false)
  else if x.e > 255 then (Spec.MBF.largest prec false, true)
  else (Spec.MBF.pack prec false x, false)

theorem finish_overflow (prec : Precision) (large : 255 < x.e) :
    finishValue prec x = (Spec.MBF.largest prec false, true) := by
  have up : 255 < (x.rounded prec true).e := by
    rw [Packed.Rounding.rounded_spec]
    cases Packed.Rounding.up true x.m <;> simp <;> split <;> simp <;> omega
  simp [finishValue, show ¬x.e ≤ 0 from by omega, up]

theorem exponent_nat (regs : Number prec x s) (lo : 0 ≤ x.e) (hi : x.e ≤ 512) :
    (s.get .X14).toNat = x.e.toNat := by
  rw [regs.exponent, ← Int.toNat_of_nonneg lo, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  omega

private theorem aligned_round (x : Magnitude) (ok : Normal prec x.m) :
    (x.rounded prec true).m % 256 = 0 := by
  rw [Packed.Rounding.rounded_spec]
  cases prec <;> cases Packed.Rounding.up true x.m <;>
    simp [Normal,Precision.width] at ok ⊢ <;> split <;> simp <;> omega

theorem round_store (sink : Sink w n i xs out prec s) (regs : Number prec x s)
    (ok : Normal prec x.m) (pos : 0 < x.e) (bound : x.e ≤ 255)
    (fuel : reserve + 4 + allowance xs + 159 ≤ gas) :
    Written w n out xs reserve (finishValue prec x) (exec gas pc%L.literalRounding s) := by
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+28+1 := ⟨gas-29, by omega⟩
  have link : Frame s (s.put .X30 pc%L.literalRounding_4) [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, enough, fr, next, run⟩ := Packed.Rounding.round (regs.frame link) ok true k
  have run := segment_exec run
  obtain ⟨l, rfl⟩ := splitGas g 2
  have pc : CPU.returnPC (s.put .X30 pc%L.literalRounding_4) .X30 = pc%L.literalRounding_4 := by
    rw [CPU.returnPC, get_put, ite_eq_left rfl]; rfl
  change exec (k+28) pc%L.roundStorage _ = exec (l+2) _ t at run
  rw [pc] at run
  rw [more (step%L.literalRounding _), run]
  scan_pc L.literalRounding_4 .. L.literalRounding_8
  have saved := ((sink.frame link).frame fr).cmp .X14 256
  obtain ⟨normal, le, hi⟩ := Packed.Rounding.rounded_normal ok true
  have exp := exponent_nat next (by omega) (by omega)
  have cmp : 256 ≤ t.get .X14 ↔ (x.rounded prec true).e > 255 := by
    rw [BitVec.le_def, exp]
    change 256 ≤ _ ↔ _
    omega
  unfold finishValue
  simp only [show ¬x.e ≤ 0 from by omega, ite_false, compared_ge, Bool.not_eq_true',
    decide_eq_false_iff_not, cmp, ite_not]
  split
  · exact overflow saved (by omega)
  · exact saved.store ⟨saved.code, next.exponent, next.mantissa⟩
      (Or.inr ⟨normal, by omega, by omega⟩) (aligned_round x ok) (by omega)

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
