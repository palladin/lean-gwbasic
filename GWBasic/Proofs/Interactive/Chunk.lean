import GWBasic.Proofs.Interactive.FinishScan

/-! One iteration of the source tokenizer. The machine may consume many
characters in a single iteration. Charge only for consumed characters
and carry the unused budget to the next iteration. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Reader (chars tokens)
open Spec.Tokenizer (chunk nextMode)

variable {w : Environment} {n i gas reserve : Nat} {xs out : List UInt8}
  {target : Bool} {s : CPU.State} {b : UInt8}

def allowance (xs : List UInt8) := 3072 * xs.length

def warning (run : Cycle Model.State) := output "Overflow\r\n".toUTF8.data.toList run

/-- After REM or DATA the assembly can retain the previous mode.
No following input, or a colon that resets both modes, makes the
choice immaterial. -/
def ModeOK (expected actual : Bool) (tail : List UInt8) : Prop :=
  actual = expected ∨ tail = [] ∨ tail.head? = some 58

/-- The suffix and warning flag come from the source operation. The
corresponding instruction sequence must reach the top of the scanner
with precisely those bytes staged and the same line-reference mode. -/
def Chunk (w : Environment) (n : Nat) (b : UInt8) (xs out : List UInt8)
    (target : Bool) (reserve : Nat) (run : Cycle Model.State) : Prop :=
  ∃ (ts : Spec.Code) (tail : List UInt8) (overflow : Bool),
    tail.length ≤ xs.length ∧ chunk target (char b) (chars xs) = (ts, chars tail, overflow) ∧
    ∃ (actual : Bool) (rest : Cycle Model.State),
      ModeOK (nextMode target (char b) ts (chars tail)) actual tail ∧
      Reached w n tail (out ++ ts.flatMap tokenBytes) actual
        pc%L.scan (reserve + 4 + allowance tail) rest ∧
      run = if overflow then warning rest else rest

/-- Local obligation at a token handler, after the common dispatch.
The entry PC determines which first bytes can reach that handler. -/
def Handler (pc : Int64) : Prop :=
  ∀ {w n i b xs out target s gas reserve},
    Tape w n i (b :: xs) out target s → tokenPC b = pc →
    s.get .X1 = CPU.widen (upper b) →
    reserve + 4 + allowance (b :: xs) ≤ gas + 27 →
    Chunk w n b xs out target reserve (exec gas pc s)

private theorem plain {target : Bool} {xs : List UInt8} (whereTo : tokenPC b = pc%L.copyChar) :
    chunk target (char b) (chars xs) = ([.char (char b)], chars xs, false) ∧ upper b = b := by
  have simple : ∀ a : UInt8, tokenPC a = pc%L.copyChar →
      (char a).isDigit = false ∧ (char a).isAlpha = false ∧
      char a ≠ '.' ∧ char a ≠ '\'' ∧ char a ≠ '"' ∧ char a ≠ '&' ∧ char a ≠ '?' ∧ upper a = a := by
    decide +kernel
  obtain ⟨digit, alpha, dot, apostrophe, quote, radix, print, fold⟩ := simple b whereTo
  refine ⟨?_, fold⟩
  simp only [chunk, digit, beq_eq_false_iff_ne.mpr dot, Bool.and_false,
    Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false, Spec.Tokenizer.read]
  simp [alpha]

theorem ordinary_copy (h : Tape w n i (b :: xs) out target s)
    (val : s.get .X1 = CPU.widen b) (gas : Nat) :
    Reached w n xs (out ++ [b]) (if b = 58 then false else target) pc%L.scan gas
      (exec (gas + 8) pc%L.copyChar s) := by
  let t := compared s .X1 58
  have ready := h.cmp .X1 58
  have test : t.equal = true ↔ b = 58 := by
    change (s.get .X1 == 58) = true ↔ _
    rw [beq_iff_eq, val]
    exact byte_eq (b := b) (v := 58)
  rw [more (step%L.copyChar _), more (step%L.copyChar_4 _)]
  by_cases colon : b = 58
  · rw [ite_eq_left colon, test.mpr colon, ite_eq_right (by decide), more (step%L.copyChar_8 _)]
    have updated := ready.setMode false
    have byte : (t.put .X12 0).get .X1 = CPU.widen b := by
      simp only [t, get_put, get_compared, ite_eq_right (show Kraken.AArch64.XReg.X12 ≠ .X1 by decide), val]
    rw [copyByte.push (s := t.put .X12 0) updated byte, more (step%L.copyByte_16 _)]
    exact ⟨_, _, _, updated.push b, Nat.le_refl _, rfl⟩
  · have off : (!t.equal) = true := by simp [← Bool.not_eq_true, test, colon]
    rw [ite_eq_right colon, ite_eq_left off, copyByte.push ready (v := b) val, more (step%L.copyByte_16 _)]
    exact ⟨_, gas+1, _, ready.push b, Nat.le_succ _, rfl⟩

theorem punctuation_copy : Handler pc%L.copyChar := by
  intro w n i b xs out target s gas reserve h pc val enough
  obtain ⟨spec, fold⟩ := plain (xs := xs) (target := target) pc
  obtain ⟨k, rfl⟩ := splitGas gas 8 (by
    unfold allowance at enough
    simp only [List.length_cons] at enough
    omega)
  rw [fold] at val
  have mode : nextMode target (char b) [.char (char b)] (chars xs) =
      if b = 58 then false else target := by
    have colon : char b = ':' ↔ b = 58 := by
      exact ⟨fun h => beq_iff_eq.mp ((char_is b 58).symm.trans (beq_iff_eq.mpr h)),
        fun h => h ▸ rfl⟩
    by_cases eq : b = 58
    · subst b; rfl
    simp [nextMode, eq, mt colon.mp eq]
  refine ⟨[.char (char b)], xs, false, Nat.le_refl _, spec, _, _, Or.inl rfl, ?_, rfl⟩
  rw [mode, show [Spec.Token.char (char b)].flatMap tokenBytes = [b] from packed_chars [b]]
  obtain ⟨j, g, t, kept, spare, go⟩ := ordinary_copy h val k
  refine ⟨j, g, t, kept, ?_, go⟩
  unfold allowance at *
  rw [List.length_cons] at enough
  omega

theorem question : Handler pc%L.scan_56 := by
  intro w n i b xs out target s gas reserve h pc _ enough
  have which : ∀ b : UInt8, tokenPC b = pc%L.scan_56 → b = 63 := by decide +kernel
  obtain rfl := which b pc
  obtain ⟨k, rfl⟩ := splitGas gas 7 (by
    unfold allowance at enough
    simp only [List.length_cons] at enough
    omega)
  rw [more (step%L.scan_56 _), more (step%L.scan_60 _), copyByte.push (h.put .X1 145) (v := 145)
      (by rw [get_put, ite_eq_left rfl]; rfl), more (step%L.copyByte_16 _)]
  refine ⟨[.keyword .print], xs, false, Nat.le_refl _, ?_, _, _, Or.inl rfl, ?_, rfl⟩
  · cases target <;> rfl
  · have code : [Spec.Token.keyword .print].flatMap tokenBytes = [145] := by decide +kernel
    rw [code]
    refine ⟨_, k, _, (h.put .X1 145).push 145, ?_, rfl⟩
    unfold allowance at *
    rw [List.length_cons] at enough
    omega

theorem comment : Handler pc%L.literalTail := by
  intro w n i b xs out target s gas reserve h pc _ enough
  have which : ∀ b : UInt8, tokenPC b = pc%L.literalTail → b = 39 := by decide +kernel
  obtain rfl := which b pc
  obtain ⟨k, rfl⟩ : ∃ k, gas = k + 4 + (39 :: xs).length * 9 := by
    refine ⟨gas - (4 + (39 :: xs).length * 9), ?_⟩
    unfold allowance at enough
    simp only [List.length_cons] at *
    omega
  refine ⟨tokens (39 :: xs), [], false, Nat.zero_le _, ?_, _, _, Or.inl rfl, ?_, rfl⟩
  · cases target <;> rfl
  · rw [packed_chars]
    obtain ⟨j, g, t, kept, spare, go⟩ := literal h k
    refine ⟨j, g, t, kept, ?_, go⟩
    unfold allowance at *
    simp only [List.length_cons, List.length_nil] at *
    omega

theorem quoted : Handler pc%L.quoted := by
  intro w n i b xs out target s gas reserve h pc val enough
  have which : ∀ b : UInt8, tokenPC b = pc%L.quoted → b = 34 := by decide +kernel
  obtain rfl := which b pc
  have length := congrArg List.length (quoted_parts xs)
  rw [List.length_append] at length
  obtain ⟨k, rfl⟩ : ∃ k, gas = k + 4 + (quotedBody xs).1.length * 11 + 4 := by
    refine ⟨gas - (8 + (quotedBody xs).1.length * 11), ?_⟩
    unfold allowance at enough
    rw [List.length_cons] at enough
    omega
  refine ⟨tokens (34 :: (quotedBody xs).1), (quotedBody xs).2, false, by omega, ?_, _, _, Or.inl rfl, ?_, rfl⟩
  · have eq : chunk target (char 34) (chars xs) =
        ((Spec.Tokenizer.quoted (chars xs)).1, (Spec.Tokenizer.quoted (chars xs)).2, false) := by
      cases target <;> rfl
    rw [eq, quote_spec]
  · rw [packed_chars]
    obtain ⟨j, g, t, kept, spare, go⟩ := quote_scan h val k
    refine ⟨j, g, t, kept, ?_, go⟩
    unfold allowance at *
    rw [List.length_cons] at enough
    omega

theorem one (words : Handler pc%L.word) (radix : Handler pc%L.basedPrefix) (number : Handler pc%L.decimal)
    (h : Tape w n i (b :: xs) out target s)
    (enough : reserve + 4 + allowance (b :: xs) ≤ gas) :
    Chunk w n b xs out target reserve (exec gas pc%L.scan s) := by
  have branches : ∀ c : UInt8, tokenPC c ∈ [pc%L.literalTail, pc%L.quoted, pc%L.scan_56, pc%L.copyChar, pc%L.word, pc%L.basedPrefix, pc%L.decimal] := by
    decide +kernel
  have any : Handler (tokenPC b) := by
    have := branches b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e | e | e | e | e <;> rw [e]
    · exact @comment
    · exact @quoted
    · exact @question
    · exact @punctuation_copy
    · exact @words
    · exact @radix
    · exact @number
  obtain ⟨g, rfl⟩ := splitGas gas 27 (by
    unfold allowance at enough
    simp only [List.length_cons] at enough
    omega)
  obtain ⟨k, t, left, ready, byte, run⟩ := dispatch h g
  rw [run]
  exact any ready rfl byte (by omega)

end GWBasic.Proofs.Interactive.Entry.Scan
