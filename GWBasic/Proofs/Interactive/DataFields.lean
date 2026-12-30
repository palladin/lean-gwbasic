import GWBasic.Proofs.Interactive.LiteralText

/-! DATA preserves its spelling and resumes tokenization at the first
unquoted colon. The two labels encode the source parser's quote flag. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Reader (chars)

both_images
variable {w : Environment} {n i : Nat} {xs out : List UInt8}
  {target : Bool} {s : CPU.State} {b : UInt8}

def dataPC (quoted : Bool) : Int64 := if quoted then pc%L.quotedData else pc%L.dataFields
def toggle (b : UInt8) (q : Bool) := if b == 34 then !q else q

private theorem fieldTest : quoteTest pc%L.dataFields_40 pc%L.dataFields pc%L.quotedData := by
  intro gas s
  rw [more (step%L.dataFields_40 _), more (step%L.dataFields_44 _)]
  simp only [compared, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ite_not]

private theorem colon (h : Tape w n i (58 :: xs) out target s) (gas : Nat) :
    Reached w n (58 :: xs) out target pc%L.scan gas (exec (gas + 6) pc%L.dataFields s) := by
  have eq : (compared (peeking s) .X1 58).equal = true := beq_iff_eq.mpr (peek h).2
  rw [dataFields.nextByte h, more (step%L.dataFields_16 _), more (step%L.dataFields_20 _), ite_eq_left eq]
  exact ⟨_, _, _, (peek h).1.cmp .X1 58, Nat.le_refl _, rfl⟩

private theorem field (h : Tape w n i (b :: xs) out target s)
    (q : Bool) (normal : ¬ (b == 58 && !q) = true) (gas : Nat) :
    Reached w n xs (out ++ [b]) target (dataPC (toggle b q)) gas
      (exec (gas + 12) (dataPC q) s) := by
  cases q with
  | false =>
    let t := compared (peeking s) .X1 58
    have val : t.get .X1 = CPU.widen b := (peek h).2
    have off : ¬t.equal = true := by
      change ¬(t.get .X1 == 58) = true
      rw [beq_iff_eq, val]
      exact fun eq => (show b ≠ 58 by simpa using normal) (byte_eq.mp eq)
    let u := push t i out b
    have quote : u.get .X1 = 34 ↔ b = 34 := by
      rw [show u.get .X1 = CPU.widen b from (push_reg _ _ _ _ .X1).trans val]
      exact byte_eq (b := b) (v := 34)
    have ready := (peek h).1.cmp .X1 58
    change Reached _ _ _ _ _ _ _ (exec _ pc%L.dataFields _)
    rw [dataFields.nextByte h, more (step%L.dataFields_16 _), more (step%L.dataFields_20 _), ite_eq_right off,
      copyData.push ready val, fieldTest, show (if u.get .X1 = 34 then (pc%L.quotedData : Int64) else pc%L.dataFields) =
        dataPC (toggle b false) by
          by_cases q : b = 34
          · rw [ite_eq_left (quote.mpr q), q]; rfl
          · rw [ite_eq_right (mt quote.mp q)]; simp [dataPC, toggle, q]]
    exact ⟨_, _, _, (ready.push b).cmp .X1 34, Nat.le_refl _, rfl⟩
  | true =>
    let u := push (peeking s) i out b
    have quote : u.get .X1 = 34 ↔ b = 34 := by
      rw [show u.get .X1 = CPU.widen b from (push_reg _ _ _ _ .X1).trans (peek h).2]
      exact byte_eq (b := b) (v := 34)
    have ready := ((peek h).1.push b).cmp .X1 34
    change Reached _ _ _ _ _ _ _ (exec _ pc%L.quotedData _)
    rw [quotedData.nextByte h, copyQuotedData.push (peek h).1 (v := b) (peek h).2, inDataTest]
    by_cases last : b = 34
    · rw [ite_eq_left (quote.mpr last), more (step%L.quotedData_40 _)]
      refine ⟨_, gas+1, _, ready, by omega, ?_⟩
      rw [last]; rfl
    · rw [ite_eq_right (mt quote.mp last)]
      refine ⟨_, gas+2, _, ready, by omega, ?_⟩
      simp only [toggle, beq_iff_eq, last, ite_false]
      rfl

theorem data_scan (h : Tape w n i xs out target s) (q : Bool) (gas : Nat) :
    ∃ seen rest, xs = seen ++ rest ∧
      Spec.Tokenizer.dataFields q (chars xs) = (chars seen, chars rest) ∧
      Reached w n rest (out ++ seen) target pc%L.scan (gas + rest.length * 12)
        (exec (gas + 6 + xs.length * 12) (dataPC q) s) := by
  induction xs generalizing s i out q gas with
  | nil =>
    have reader : Reads (dataPC q) (if q then pc%L.quotedData_16 else pc%L.dataFields_16) := by
      cases q
      · exact dataFields
      · exact quotedData
    rw [List.length_nil, Nat.zero_mul, Nat.add_zero]
    refine ⟨[], [], rfl, rfl, ?_⟩
    rw [List.append_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact ⟨_, gas+6, _, h, by omega, (reader.endOfText h (gas + 2)).trans
      (scan.endOfText h (gas + 2)).symm⟩
  | cons b xs ih =>
    have key : Spec.Tokenizer.dataFields q (chars (b :: xs)) =
        if b == 58 && !q then ([], chars (b :: xs))
        else let rest := Spec.Tokenizer.dataFields (toggle b q) (chars xs)
             (Char.ofNat b.toNat :: rest.1, rest.2) := by
      unfold chars
      rw [List.map_cons, Spec.Tokenizer.dataFields]
      rw [show (Char.ofNat b.toNat == ':') = (b == 58) from char_is b 58,
        show (Char.ofNat b.toNat == '"') = (b == 34) from char_is b 34]
      rfl
    by_cases stop : (b == 58 && !q) = true
    · rw [ite_eq_left stop] at key
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at stop
      obtain ⟨rfl, rfl⟩ := stop
      refine ⟨[], _, rfl, key, ?_⟩
      rw [List.append_nil]
      rw [show gas + 6 + (58 :: xs).length * 12 = gas + (58 :: xs).length * 12 + 6 by omega]
      exact colon h _
    · rw [ite_eq_right stop] at key
      obtain ⟨j, g, t, kept, enough, step⟩ := field h q stop (gas + 6 + xs.length * 12)
      obtain ⟨k, rfl⟩ : ∃ k, g = k + 6 + xs.length * 12 := ⟨g - (6 + xs.length * 12), by omega⟩
      obtain ⟨seen, rest, parts, spec, a, r, u, hu, floor, run⟩ := ih kept (toggle b q) k
      refine ⟨b :: seen, rest, by rw [parts]; rfl, ?_, a, r, u, ?_, by omega, ?_⟩
      · rw [key, spec]; rfl
      · simpa only [List.append_assoc, List.singleton_append] using hu
      · rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc, step, run]

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
