import GWBasic.Proofs.Interactive.Decimal.ExponentDigits

/-! Enter the exponent scanner. Only a plus or minus moves
both input cursors past the sign. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Spec.Workspace} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {negative : Bool} {width : Word} {es : List UInt8}

def sign (xs : List UInt8) := xs.headD 0 == 45

def unsigned (xs : List UInt8) :=
  if xs.headD 0 = 43 ∨ xs.headD 0 = 45 then xs.tail else xs

theorem unsigned_length (xs : List UInt8) : (unsigned xs).length ≤ xs.length := by
  unfold unsigned; split <;> simp

theorem exponent_init (h : Tape w n i (b :: xs) (out ++ stage p ds) target s)
    (fields : Registers i out p ds s) (code : s.get .X15 = width) (gas : Nat) :
    ∃ t, Tape w n (i+1) xs (out ++ stage p ds) target t ∧
      Exponent out p ds false width (i+1) [] t ∧ t.get .X4 = .ofNat 64 (i+1) ∧
      exec (gas+4) pc%L.exponentStart s = exec gas pc%L.exponentStart_16 t := by
  let u := advance ((s.put .X14 0).put .X16 0)
  let t := u.put .X4 (u.get .X2)
  have ready := ((h.put .X14 0).put .X16 0).advance
  have fr : Frame s t [.X14, .X16, .X2, .X4] :=
    (((Frame.refl.put (by decide)).put (by decide)).put (by decide)).put (by decide)
  have regs := fields.frame fr
  refine ⟨t, ready.put .X4 _, ⟨regs.keep (Nat.le_succ _) (fun _ _ => rfl), ?_,
    (fr.reg _ (by decide)).trans code, ?_⟩, ?_, ?_⟩
  · simp [t, u, advance, get_put, mode]
  · simp [t, u, advance, get_put]; rfl
  · rw [show t = u.put .X4 _ from rfl, get_put, ite_eq_left rfl]; exact ready.source
  · execute_pc L.exponentStart .. L.exponentStart_12
    rfl

theorem Exponent.frame {rs : List XReg} (h : Exponent out p ds negative width i es s)
    (fr : Frame s t rs) (pos : i ≤ j)
    (fixed : ∀ r ∈ fixedRegs, r ∉ rs := by decide)
    (keep : ∀ r ∈ [XReg.X14, .X15, .X16], r ∉ rs := by decide) :
    Exponent out p ds negative width j es t :=
  ⟨(h.toRegisters.frame fr fixed).keep pos (fun _ _ => rfl),
    (fr.reg _ (keep _ (by decide))).trans h.sign,
    (fr.reg _ (keep _ (by decide))).trans h.sizeCode,
    (fr.reg _ (keep _ (by decide))).trans h.exponent⟩

private theorem consume (h : Tape w n i (b :: xs) (out ++ stage p ds) target s)
    (state : Exponent out p ds negative width i [] s) (gas : Nat) :
    ∃ t, Tape w n (i+1) xs (out ++ stage p ds) target t ∧
      Exponent out p ds negative width (i+1) [] t ∧ t.get .X4 = .ofNat 64 (i+1) ∧
      exec (gas+2) pc%L.exponentSign s = exec gas pc%L.exponentChar t := by
  let t := (advance s).put .X4 ((advance s).get .X2)
  have fr : Frame s t [.X2, .X4] := (Frame.refl.put (by decide)).put (by decide)
  refine ⟨t, h.advance.put .X4 _, state.frame fr (Nat.le_succ _), ?_, ?_⟩
  · rw [show t = (advance s).put _ _ from rfl, get_put, ite_eq_left rfl]; exact h.advance.source
  · execute_pc L.exponentSign .. L.exponentSign_4
    rfl

private theorem loaded_sign (s : CPU.State) (gas : Nat) :
    exec (gas+2) pc%L.exponentStart_16 s = exec gas pc%L.exponentStart_24 (loaded s) := by
  execute_pc L.exponentStart_16 .. L.exponentStart_20
  simp [get_put, read_put, loaded]

theorem read_sign (h : Tape w n i xs (out ++ stage p ds) target s)
    (state : Exponent out p ds false width i [] s)
    (mark : s.get .X4 = .ofNat 64 i) (gas : Nat) :
    ∃ j g t, gas ≤ g ∧ Tape w n j (unsigned xs) (out ++ stage p ds) target t ∧
      Exponent out p ds (sign xs) width j [] t ∧ t.get .X4 = .ofNat 64 j ∧
      exec (gas+9) pc%L.exponentStart_16 s = exec g pc%L.exponentChar t := by
  rw [loaded_sign]
  execute_pc L.exponentStart_24 .. L.exponentStart_28
  have fr : Frame s (compared (loaded s) .X1 43) [.X1, .X27] :=
    ((Frame.refl.put (by decide)).put (by decide)).cmp
  have ready := h.load.cmp .X1 43
  by_cases plus : xs.headD 0 = 43
  · have eq : (loaded s).get .X1 = 43 := by rw [loaded_byte h, plus]; rfl
    rw [ite_eq_left (by simp [compared_eq, eq])]
    simp only [sign, unsigned, plus, true_or, ite_true]
    cases xs with
    | nil => contradiction
    | cons b tail =>
      obtain ⟨t, tape, regs, pos, run⟩ :=
        consume ready (state.frame fr (Nat.le_refl _)) (gas+3)
      exact ⟨_, _, t, by omega, tape, regs, pos, run⟩
  · have ne : (loaded s).get .X1 ≠ 43#64 := by
      rw [loaded_byte h]; exact mt (byte_eq (v := 43)).mp plus
    rw [ite_eq_right (by simp [compared_eq, ne])]
    execute_pc L.exponentStart_32 .. L.exponentStart_36
    by_cases minus : xs.headD 0 = 45
    · have eq : (loaded s).get .X1 = 45 := by rw [loaded_byte h, minus]; rfl
      rw [ite_eq_right (by simp [compared_eq, get_compared, eq]), more (step%L.exponentStart_40 _)]
      let t := (compared (compared (loaded s) .X1 43) .X1 45).put .X14 1
      have ft : Frame s t [.X1, .X27, .X14] := (fr.weaken (by decide)).cmp.put (by decide)
      have neg : Exponent out p ds true width i [] t :=
        ⟨state.toRegisters.frame ft, by simp [t, get_put, mode],
          (ft.reg _ (by decide)).trans state.sizeCode, (ft.reg _ (by decide)).trans state.exponent⟩
      simp only [sign, unsigned, minus, or_true, ite_true, beq_self_eq_true]
      cases xs with
      | nil => contradiction
      | cons b tail =>
        obtain ⟨u, tape, regs, pos, run⟩ := consume (tape_frame h ft) neg gas
        exact ⟨_, _, u, Nat.le_refl _, tape, regs, pos, run⟩
    · have off : (loaded s).get .X1 ≠ 45#64 := by
        rw [loaded_byte h]; exact mt (byte_eq (v := 45)).mp minus
      rw [ite_eq_left (by simp [compared_eq, get_compared, off])]
      simp only [sign, unsigned, plus, minus, false_or, ite_false, beq_eq_false_iff_ne.mpr minus]
      exact ⟨i, gas+3, _, by omega, ready.cmp .X1 45, state.frame fr.cmp (Nat.le_refl _),
        (fr.reg .X4 (by decide)).trans mark, rfl⟩

end GWBasic.Proofs.Interactive.Entry.Scan.Decimal
