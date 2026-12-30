import GWBasic.Proofs.Interactive.ScanBlocks

/-! Literal scanner loops. The specification works with characters,
while the quotation copies the corresponding bytes verbatim. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Reader (chars tokens)

both_images
variable {w : Environment} {n i gas : Nat} {xs out : List UInt8}
  {target : Bool} {s : CPU.State}

def Reached (w : Environment) (n : Nat) (xs out : List UInt8)
    (target : Bool) (pc : Int64) (reserve : Nat) (run : Outcome) : Prop :=
  ∃ (j g : Nat) (t : CPU.State), Tape w n j xs out target t ∧ reserve ≤ g ∧
    run = exec g pc t

theorem packed_chars (xs : List UInt8) :
    (tokens xs).flatMap tokenBytes = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (Char.ofNat b.toNat).toNat.toUInt8 :: (tokens xs).flatMap tokenBytes = _
    simp [Reader.char_code, ih]

/-- Apostrophes and REM make the entire remainder literal. Each
nonzero byte costs nine instructions. The final read is shared with scan. -/
theorem literal (h : Tape w n i xs out target s) (gas : Nat) :
    Reached w n [] (out ++ xs) target pc%L.scan (gas + 4)
      (exec (gas + 4 + xs.length * 9) pc%L.literalTail s) := by
  induction xs generalizing s i out with
  | nil =>
    rw [List.append_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact ⟨_, _, _, h, Nat.le_refl _, (literalTail.endOfText h gas).trans (scan.endOfText h gas).symm⟩
  | cons b xs ih =>
    rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc, literalTail.nextByte h,
      copyTail.push (peek h).1 (v := b) (peek h).2, more (step%L.literalTail_32 _)]
    simpa only [List.append_assoc, List.singleton_append] using ih ((peek h).1.push b)

/-- A quote terminates a quoted span. Quoted DATA and ordinary strings
use the same test but return to different loops. -/
def quoteTest (pc again endQuote : Int64) : Prop :=
  ∀ gas s, exec (gas + 2) pc s =
    exec gas (if s.get .X1 = 34 then endQuote else again) (compared s .X1 34)

theorem inStringTest : quoteTest pc%L.inQuote_32 pc%L.inQuote pc%L.inQuote_40 := by
  intro gas s
  rw [more (step%L.inQuote_32 _), more (step%L.inQuote_36 _)]
  simp only [compared, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ite_not]

theorem inDataTest : quoteTest pc%L.quotedData_32 pc%L.quotedData pc%L.quotedData_40 := by
  intro gas s
  rw [more (step%L.quotedData_32 _), more (step%L.quotedData_36 _)]
  simp only [compared, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ite_not]

abbrev beforeQuote (xs : List UInt8) := (xs.takeWhile (· != 34))
def quotedBody (xs : List UInt8) : List UInt8 × List UInt8 :=
  let head := beforeQuote xs
  let rest := xs.drop head.length
  (head ++ (if rest.isEmpty then [] else [34]), rest.tail)

private theorem quoted_nil : quotedBody [] = ([], []) := rfl
private theorem quoted_end (xs : List UInt8) : quotedBody (34 :: xs) = ([34], xs) := by
  simp [quotedBody, beforeQuote]

private theorem quoted_more {b : UInt8} (notEnd : b ≠ 34) (xs : List UInt8) :
    quotedBody (b :: xs) = (b :: (quotedBody xs).1, (quotedBody xs).2) := by
  simp [quotedBody, beforeQuote, notEnd]

theorem byte_eq {b v : UInt8} : CPU.widen b = CPU.widen v ↔ b = v := by
  rw [← BitVec.toNat_inj, Reader.wide, Reader.wide, UInt8.toNat_inj]

theorem string (h : Tape w n i xs out target s) (gas : Nat) :
    Reached w n (quotedBody xs).2 (out ++ (quotedBody xs).1) target pc%L.scan (gas + 4)
      (exec (gas + 4 + (quotedBody xs).1.length * 11) pc%L.inQuote s) := by
  induction xs generalizing s i out gas with
  | nil =>
    rw [quoted_nil, List.append_nil]
    exact ⟨_, _, _, h, Nat.le_refl _, (inQuote.endOfText h gas).trans (scan.endOfText h gas).symm⟩
  | cons b xs ih =>
    let t := push (peeking s) i out b
    have val : t.get .X1 = CPU.widen b :=
      (push_reg _ _ _ _ .X1).trans (peek h).2
    have same := ((peek h).1.push b).cmp .X1 34
    by_cases last : b = 34
    · subst b
      rw [quoted_end]
      change Reached w n xs (out ++ [34]) target pc%L.scan (gas + 4) (exec (gas + 4 + 11) pc%L.inQuote s)
      rw [inQuote.nextByte h, copyQuote.push (peek h).1 (v := 34) (peek h).2,
        inStringTest, ite_eq_left (show t.get .X1 = 34 from val), more (step%L.inQuote_40 _)]
      exact ⟨_, _, _, same, Nat.le_refl _, rfl⟩
    · have ne : t.get .X1 ≠ 34 := fun eq => last (byte_eq.mp (val.symm.trans eq))
      rw [quoted_more last]
      simp only [List.length_cons, Nat.succ_mul, ← Nat.add_assoc]
      rw [inQuote.nextByte h, copyQuote.push (peek h).1 (v := b) (peek h).2,
        inStringTest, ite_eq_right ne]
      obtain ⟨j, g, u, kept, enough, run⟩ := ih same (gas + 1)
      refine ⟨j, g, u, ?_, by omega, ?_⟩
      · simpa only [List.append_assoc, List.singleton_append] using kept
      · rw [show gas + 4 + (quotedBody xs).1.length * 11 + 1 =
              gas + 1 + 4 + (quotedBody xs).1.length * 11 by omega]
        exact run

theorem quoted_parts (xs : List UInt8) :
    (quotedBody xs).1 ++ (quotedBody xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases last : b = 34
    · subst b; rw [quoted_end]; rfl
    · simp [quoted_more last, ih]

theorem char_is (b v : UInt8) :
    (Char.ofNat b.toNat == Char.ofNat v.toNat) = (b == v) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← Char.toNat_inj, Reader.char_code, Reader.char_code, UInt8.toNat_inj]

theorem quote_spec (xs : List UInt8) :
    Spec.Tokenizer.quoted (chars xs) =
      (tokens (34 :: (quotedBody xs).1), chars (quotedBody xs).2) := by
  have eq : ((· != '"') ∘ fun b : UInt8 => Char.ofNat b.toNat) = (· != 34) := by
    funext b
    exact congrArg (!·) (char_is b 34)
  simp only [Spec.Tokenizer.quoted, chars, List.takeWhile_map, eq, List.length_map,
    ← List.map_drop, List.isEmpty_map, tokens, quotedBody, beforeQuote,
    List.map_cons, List.map_append, List.map_tail, List.cons_append]
  split <;> rfl

theorem quote_scan (h : Tape w n i (34 :: xs) out target s)
    (val : s.get .X1 = 34) (gas : Nat) :
    Reached w n (quotedBody xs).2 (out ++ 34 :: (quotedBody xs).1) target pc%L.scan (gas + 4)
      (exec (gas + 4 + (quotedBody xs).1.length * 11 + 4) pc%L.quoted s) := by
  rw [openQuote.push h (v := 34) val]
  simpa only [List.append_assoc, List.singleton_append] using string (h.push 34) gas

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
