import GWBasic.Proofs.Interactive.Control.LineNumber

/-! The shared line-number routine entered from a token buffer, at
arbitrary offsets in a stored program or at the direct command area. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code spaces)
open Reader

abbrev lineRegs : List XReg := [.X1, .X4, .X5, .X17, .X19, .X27]
abbrev readRegs : List XReg := [.X0, .X20] ++ lineRegs

theorem lineSpace : Spaces pc%L.lineSpace pc%L.lineLimit := by
  space_loop step%L.lineSpace step%L.lineSpace_4 step%L.lineSpace_8 step%L.lineSpace_12 step%L.lineSpace_16 step%L.lineSpace_20

variable {xs : Code} {stop n gas reserve : Nat} {m : CPU.State}

private theorem digitSum (_small : n < 6553) {b : UInt8} (d : digit b) :
    BitVec.ofNat 64 n * 10 + CPU.widen b - 48 =
      BitVec.ofNat 64 (10*n+(b.toNat-48)) := by
  rw [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, wide]
  change (2^64 - 48 + (((n % 2^64 * 10) % 2^64 + b.toNat) % 2^64)) % 2^64 =
    (10*n+(b.toNat-48)) % 2^64
  unfold digit at d
  omega

private theorem consumeDigit (cur : Cursor stop xs m) (d : digit (head xs))
    (small : n < 6553) (ten : m.get .X0 = 10) (value : m.get .X17 = .ofNat 64 n) (gas : Nat) :
    ∃ t, exec (gas+4+leading (packed xs.tail)*6+4) pc%L.lineDigit m = exec gas pc%L.lineLimit t ∧
      Frame m t lineRegs ∧ Cursor stop (spaces xs.tail) t ∧
      t.get .X17 = .ofNat 64 (10*n+digitValue xs) := by
  obtain ⟨c, tail, rfl, _, _, _⟩ := digit_token cur.ok d
  let code := Spec.Token.char c :: tail
  have pos := cur.toBuffer.nextPtr cur.ptr rfl
  have go : ∃ t, exec (gas+4+leading (packed tail)*6+4) pc%L.lineDigit m =
      exec (gas+4+leading (packed tail)*6) pc%L.lineSpace t ∧ Frame m t lineRegs ∧
      t.get .X4 = .ofNat 64 (address stop tail) ∧ t.get .X17 = .ofNat 64 (10*n+digitValue code) := by
    rw [more (step%L.lineDigit _), value, ten, cur.val, more (step%L.lineDigit_4 _), get_put, ite_eq_left rfl,
      digitSum small d, more (step%L.lineDigit_8 _), more (step%L.lineDigit_12 _)]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp only [get_put, ite_true, show XReg.X19 ≠ .X4 by decide,
      show XReg.X19 ≠ .X17 by decide, show XReg.X4 ≠ .X17 by decide,
      show XReg.X17 ≠ .X4 by decide, ite_false, pos]
    rfl
  obtain ⟨a, read, fr, idx, num⟩ := go
  obtain ⟨t, skip, keep, next⟩ := Cursor.skip lineSpace gas
    (cur.toBuffer.tail.keep fr.mem) idx
  exact ⟨t, read.trans skip, fr.trans (keep.weaken (by decide)), next,
    (keep.reg _ (by decide)).trans num⟩

private theorem decideNext (cur : Cursor stop xs m) (bound : n ≤ 65529)
    (value : m.get .X17 = .ofNat 64 n) (limit : m.get .X20 = 6553) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.lineLimit m =
      exec g (if n < 6553 ∧ digit (head xs) then pc%L.lineDigit else pc%L.lineNumberEnd) t ∧ Frame m t [.X5] := by
  rw [more (step%L.lineLimit _), BitVec.shiftLeft_zero, more (step%L.lineLimit_4 _), compared_ge, value, limit]
  have lt : 6553 ≤ BitVec.ofNat 64 n ↔ ¬n < 6553 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat]
    change 6553 ≤ n % 2^64 ↔ _
    omega
  by_cases high : n < 6553
  · rw [ite_eq_right (by rw [decide_eq_true_eq, lt]; omega), more (step%L.lineLimit_8 _),
      more (step%L.lineLimit_12 _), more (step%L.lineLimit_16 _)]
    simp only [get_compared, cur.val, compared_ge, get_put, ite_true, Bool.not_eq_true',
      decide_eq_false_iff_not, bySub, Classical.not_not, high, true_and]
    exact ⟨gas, _, Nat.le_refl _, rfl, (Frame.refl.cmp.put (by decide)).cmp⟩
  · rw [ite_eq_left (by rw [decide_eq_true_eq, lt]; omega), ite_eq_right (by omega)]
    exact ⟨_, _, Nat.le_add_right _ _, rfl, Frame.refl.cmp⟩

open Spec.Parser (returnPoint)

/-- Reading a destination consumes just digits and spaces. It cannot
change the place at which RETURN will resume. -/
structure AfterNumber (xs ys : Code) : Prop where
  split : (splitArgs xs).2 = (splitArgs ys).2
  resume : returnPoint false false xs = returnPoint false false ys
  reach : Reach xs → Reach ys

theorem return_spaces (xs : Code) :
    returnPoint false false (spaces xs) = returnPoint false false xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [spaces, List.dropWhile_cons]
    split
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      exact ih
    · rfl

private theorem afterDigit (ok : Store.CodeOK xs) (d : digit (head xs)) :
    AfterNumber xs (spaces xs.tail) := by
  have special : ∀ b : UInt8, digit b → Char.ofNat b.toNat ≠ ':' ∧
      Char.ofNat b.toNat ≠ '\'' ∧ Char.ofNat b.toNat ≠ '"' := by decide +kernel
  obtain ⟨col,apost,quote⟩ := special _ d
  obtain ⟨tail, eq⟩ := head_digit ok d
  rw [eq, List.tail_cons]
  refine ⟨?_, ?_, fun h => (h.tail (by simp [Lexical.stepMode, quote, apost])).spaces⟩
  · rw [split_spaces, split_cons _ (by simp [col]) (by simp [apost]) (by simp [quote])]
  · rw [return_spaces,returnPoint]
    simp [col,apost,quote]

private theorem loop (cur : Cursor stop xs m) (d : digit (head xs)) (small : n < 6553)
    (ten : m.get .X0 = 10) (value : m.get .X17 = .ofNat 64 n) (limit : m.get .X20 = 6553)
    (budget : reserve + 1 + 13*size xs ≤ gas) :
    ∃ g t y v, reserve ≤ g ∧ exec gas pc%L.lineDigit m = exec g (CPU.returnPC m .X30) t ∧
      Frame m t lineRegs ∧ Cursor stop y t ∧ v ≤ 65529 ∧ t.get .X17 = .ofNat 64 v ∧
      numberFrom (10*n+digitValue xs) xs.tail = (v, (splitArgs y).1) ∧
      AfterNumber xs y := by
  induction xs using (measure size).wf.induction generalizing n gas m with
  | h xs ih =>
    have len : size xs = 1 + size xs.tail := by
      obtain ⟨c, tail, rfl, _⟩ := digit_token cur.ok d
      exact size_cons _ _
    have tail := cur.ok.sub (List.tail_suffix xs).subset
    have away := leading_size tail
    have rest := afterDigit cur.ok d
    let num := 10*n+digitValue xs
    have bound : num ≤ 65529 := by unfold num digitValue; unfold digit at d; omega
    obtain ⟨k, rfl⟩ : ∃ k, gas = k+5+4+leading (packed xs.tail)*6+4 :=
      ⟨gas-(13+leading (packed xs.tail)*6), by omega⟩
    obtain ⟨a, read, fr, next, val⟩ := consumeDigit cur d small ten value (k+5)
    obtain ⟨g, b, lo, test, keep⟩ := decideNext next bound val ((fr.reg _ (by decide)).trans limit) k
    have frame := fr.trans (keep.weaken (by decide))
    have current := next.keep keep
    rw [read, test, numberFrom_step _ tail]
    by_cases moreDigits : num < 6553 ∧ digit (head (spaces xs.tail))
    · rw [ite_eq_left moreDigits, ite_eq_left moreDigits]
      obtain ⟨u, t, y, v, left, run, saved, last, le, found, result, after⟩ := ih (spaces xs.tail)
        (show size (spaces xs.tail) < size xs by omega) current moreDigits.2 moreDigits.1
        ((frame.reg _ (by decide)).trans ten) ((keep.reg _ (by decide)).trans val)
        ((frame.reg _ (by decide)).trans limit) (gas := g) (by omega)
      rw [frame.ret] at run
      exact ⟨u, t, y, v, left, run, frame.trans saved, last, le, found, result,
        ⟨rest.split.trans after.split, rest.resume.trans after.resume, after.reach ∘ rest.reach⟩⟩
    · obtain ⟨u, rfl⟩ := splitGas g 1
      rw [ite_eq_right moreDigits, ite_eq_right moreDigits, more (step%L.lineNumberEnd _), frame.ret]
      exact ⟨u, b, _, num, by omega, rfl, frame, current, bound, (keep.reg _ (by decide)).trans val,
        rfl, rest⟩

theorem readReference (cur : Cursor stop xs m) (d : digit (head xs))
    (budget : reserve + 29839 ≤ gas) :
    ∃ g t y v, reserve ≤ g ∧ exec gas pc%L.readLineNumber m = exec g (CPU.returnPC m .X30) t ∧
      Frame m t readRegs ∧ Cursor stop y t ∧ v ≤ 65529 ∧ t.get .X17 = .ofNat 64 v ∧
      reference xs = some (v, (splitArgs y).1) ∧ AfterNumber xs y := by
  let a := ((m.put .X17 0).put .X0 10).put .X20 6553
  have fr : Frame m a readRegs := by unfold a; keep_registers
  have initial : Frame m a [.X17, .X0, .X20] := by unfold a; keep_registers
  obtain ⟨k, rfl⟩ := splitGas gas 3
  have := cur.bound
  obtain ⟨g, t, y, v, left, run, keep, last, le, val, result, rest⟩ :=
    loop (cur.keep initial) d (by decide : 0 < 6553) (by simp [a, get_put]) (by simp [a, get_put])
      (by simp [a, get_put]) (gas := k) (reserve := reserve) (by omega)
  rw [fr.ret] at run
  rw [reference_start cur.ok d]
  simp only [Nat.mul_zero, Nat.zero_add] at result
  rw [result]
  refine ⟨g, t, y, v, left, ?_, fr.trans (keep.weaken (by decide)), last, le, val, rfl, rest⟩
  execute_pc L.readLineNumber .. L.readLineNumber_8
  exact run

end GWBasic.Proofs.Interactive.Entry.Flow
