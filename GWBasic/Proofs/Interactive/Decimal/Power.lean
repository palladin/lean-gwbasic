import GWBasic.Proofs.Interactive.Decimal.Sign

/-! A percent following the exponent is consumed. In every other
case X4 returns to the last sign or digit, preserving trailing spaces. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Spec.Workspace} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {negative : Bool} {width : Word} {es : List UInt8}

variable {rest tail : List UInt8}

def signed (negative : Bool) (es : List UInt8) : Int :=
  let n : Int := coefficient (chars es)
  if negative then -n else n

def bias (z : Int) : Word := .ofNat 64 (1024 + max (-512) (min z 512)).toNat

def percent (xs : List UInt8) :=
  if (afterSpaces xs).headD 0 = 37 then (afterSpaces xs).tail else xs

theorem after_length (xs : List UInt8) : (afterSpaces xs).length ≤ xs.length := by
  have := spaces_length xs; omega

theorem percent_length (xs : List UInt8) : (percent xs).length ≤ xs.length := by
  unfold percent
  have := after_length xs
  split <;> simp <;> omega

theorem char_code_eq (b k : UInt8) :
    Char.ofNat b.toNat = Char.ofNat k.toNat ↔ b = k := by
  rw [← beq_iff_eq, char_is, beq_iff_eq]

private theorem at_sign (xs : List UInt8) :
    (match chars xs with
      | '-' :: tail => (true, tail)
      | '+' :: tail => (false, tail)
      | _ => (false, chars xs)) = (sign xs, chars (unsigned xs)) := by
  cases xs with
  | nil => rfl
  | cons b tail =>
    by_cases plus : b = 43
    · subst b; rfl
    by_cases minus : b = 45
    · subst b; rfl
    have ne₁ : Char.ofNat b.toNat ≠ '-' := mt (char_code_eq b 45).mp minus
    have ne₂ : Char.ofNat b.toNat ≠ '+' := mt (char_code_eq b 43).mp plus
    simp [chars, unsigned, sign, plus, minus, ne₁, ne₂]

private theorem at_percent (xs : List UInt8) :
    (match (chars xs).dropWhile (· == ' ') with
      | '%' :: more => more
      | _ => chars xs) = chars (percent xs) := by
  rw [chars_spaces, percent]
  cases afterSpaces xs with
  | nil => rfl
  | cons b tail =>
    by_cases pct : b = 37
    · subst b; rfl
    have ne : Char.ofNat b.toNat ≠ '%' := mt (char_code_eq b 37).mp pct
    simp [chars, pct, ne]

theorem exponent_source (src : Spec.Tokenizer.digits (chars (unsigned xs)) =
    (chars es, chars rest)) :
    Spec.Tokenizer.exponent (chars xs) = (signed (sign xs) es, chars (percent rest)) := by
  let parse (input : Bool × List Char) :=
    let result := Spec.Tokenizer.digits input.2
    let n : Int := coefficient result.1
    let after := match result.2.dropWhile (· == ' ') with
      | '%' :: more => more
      | _ => result.2
    (if input.1 then -n else n, after)
  refine (congrArg parse (at_sign xs)).trans ?_
  simp only [parse, src]
  exact Prod.ext rfl (at_percent rest)

theorem bias_negative (es : List UInt8) : 1024 - BitVec.ofNat 64 (power es) =
    bias (signed true es) := by
  rw [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_ofNat, bias, BitVec.toNat_ofNat]
  change (2^64 - (power es % 2^64) + 1024) % 2^64 = _
  unfold power signed
  rw [ite_eq_left rfl]
  omega

theorem bias_positive (es : List UInt8) : BitVec.ofNat 64 (power es) + 1024 =
    bias (signed false es) := by
  rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, bias, BitVec.toNat_ofNat]
  change (power es % 2^64 + 1024) % 2^64 = _
  unfold power signed
  rw [ite_eq_right (by decide)]
  omega

theorem mark_next (h : Tape w n i (b :: xs) out target s) :
    Tape w n (i+1) xs out target (reset (s.put .X4 (s.get .X2 + 1))) := by
  refine h.advance.keep rfl ?_
  intro r hr
  have ne : XReg.X4 ≠ r := by rintro rfl; revert hr; decide
  simp [reset, get_put, ne]

theorem reset_keep {rs : List XReg} (h : Tape w n i xs out target (reset s))
    (fr : Frame s t rs) (fixed : ∀ r ∈ stable, r ∉ rs := by decide)
    (keep : XReg.X4 ∉ rs := by decide) : Tape w n i xs out target (reset t) := by
  refine h.keep fr.mem ?_
  intro r hr
  simp only [reset, get_put, fr.reg _ (fixed r hr), fr.reg _ keep]

theorem end_exponent (h : Gap w n i xs (out ++ stage p ds) target s)
    (state : Exponent out p ds negative width i es s) (gas : Nat) :
    ∃ j g t, gas ≤ g ∧ Tape w n j (percent xs) (out ++ stage p ds) target (reset t) ∧
      Exponent out p ds negative width j es t ∧ exec (gas+3) pc%L.exponentEnd s = exec g pc%L.powerSign t := by
  execute_pc L.exponentEnd .. L.exponentEnd_4
  by_cases pct : (afterSpaces xs).headD 0 = 37
  · have eq : s.get .X1 = 37 := by rw [h.val, pct]; rfl
    rw [ite_eq_right (by simp [compared_eq, eq]), more (step%L.exponentEnd_8 _), percent, ite_eq_left pct]
    let t := (compared s .X1 37).put .X4 ((compared s .X1 37).get .X2 + 1)
    have fr : Frame s t [.X4] := Frame.refl.cmp.put (by decide)
    have next := (h.cmp .X1 37).look
    cases he : afterSpaces xs with
    | nil => rw [he] at pct; contradiction
    | cons b tail =>
      rw [he] at next
      exact ⟨_, gas, t, Nat.le_refl _, mark_next next, state.frame fr (by omega), rfl⟩
  · have ne : s.get .X1 ≠ 37#64 := by rw [h.val]; exact mt (byte_eq (v := 37)).mp pct
    rw [ite_eq_left (by simp [compared_eq, ne]), percent, ite_eq_right pct]
    have fr : Frame s (compared s .X1 37) [] := Frame.refl.cmp
    exact ⟨i, gas+1, _, by omega, (h.cmp .X1 37).saved, state.frame fr (Nat.le_refl _), rfl⟩

theorem power_sign (state : Exponent out p ds negative width i es s) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.powerSign s = exec g pc%L.autoPrecision t ∧
      Frame s t [.X0, .X16] ∧ t.get .X16 = bias (signed negative es) := by
  execute_pc L.powerSign .. L.powerSign_4
  cases negative with
  | false =>
    have zero : s.get .X14 = 0 := state.sign
    rw [ite_eq_left (by simp [compared_eq, zero]), more (step%L.positivePower _)]
    refine ⟨_, _, by omega, rfl, Frame.refl.cmp.put (by decide), ?_⟩
    rw [get_put, ite_eq_left rfl, get_compared, state.exponent]
    exact bias_positive es
  | true =>
    have one : s.get .X14 = 1 := state.sign
    rw [ite_eq_right (by simp [compared_eq, one])]
    execute_pc L.powerSign_8 .. L.powerSign_16
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, state.exponent]
      exact bias_negative es

theorem read_exponent (h : Tape w n i (b :: xs) (out ++ stage p ds) false s)
    (fields : Registers i out p ds s) (code : s.get .X15 = width) (floor : Nat)
    (enough : floor + allowance xs + 29 ≤ gas) :
    ∃ (tail : List UInt8) (j g : Nat) (t : CPU.State) (z : Int),
      tail.length ≤ xs.length ∧ Spec.Tokenizer.exponent (chars xs) = (z, chars tail) ∧
      floor + allowance tail ≤ g + 6*capacity ∧
      Tape w n j tail (out ++ stage p ds) false (reset t) ∧ Registers j out p ds t ∧
      t.get .X15 = width ∧ t.get .X16 = bias z ∧ exec gas pc%L.exponentStart s = exec g pc%L.autoPrecision t := by
  unfold allowance at enough
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+9+4 := ⟨gas-13, by omega⟩
  obtain ⟨a, ta, ra, pos, init⟩ := exponent_init h fields code (k+9)
  obtain ⟨ia, ga, c, room, tc, rc, mark, start⟩ := read_sign ta ra pos k
  have len := unsigned_length xs
  obtain ⟨es, rest, j, g, u, src, _, size, spare, gap, final, run⟩ :=
    (exponent_digits out p ds (sign xs) width).run tc rc mark (gas := ga)
      (floor+3024*xs.length+8) (by omega)
  rw [List.nil_append] at final
  have lead := leading_le rest
  have bound := gap.saved.legal.bound
  obtain ⟨l, rfl⟩ : ∃ l, g = l+5+3 := ⟨g-8, by omega⟩
  obtain ⟨j', g', v, room', next, rv, done⟩ := end_exponent gap final (l+5)
  obtain ⟨l', rfl⟩ : ∃ l', g' = l'+5 := ⟨g'-5, by omega⟩
  obtain ⟨g, t, left, frun, fr, value⟩ := power_sign rv l'
  have pct := percent_length rest
  refine ⟨percent rest, j', g, t, _, by omega, exponent_source src, ?_,
    reset_keep next fr, rv.toRegisters.frame fr, (fr.reg _ (by decide)).trans rv.sizeCode,
    value, init.trans (start.trans (run.trans (done.trans frun)))⟩
  unfold allowance
  omega

end GWBasic.Proofs.Interactive.Entry.Scan.Decimal
