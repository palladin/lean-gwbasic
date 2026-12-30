import GWBasic.Proofs.Interactive.ReaderSteps

/-! The shared line-number loop keeps two cursors. X4 walks over spaces,
while X19 stays just after the last digit that was part of the number. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images
namespace Reader

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {s t : CPU.State} {line xs origin : List UInt8} {w : Spec.Workspace} {n gas : Nat}

def chars (xs : List UInt8) := xs.map (fun b => Char.ofNat b.toNat)
def tokens (xs : List UInt8) := (chars xs).map Spec.Token.char
def digit (b : UInt8) := 48 ≤ b.toNat ∧ b.toNat < 58

instance (b : UInt8) : Decidable (digit b) := by unfold digit; infer_instance

def pos (line xs : List UInt8) := BitVec.ofNat 64 (line.length - xs.length)

theorem char_code (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat := by
  have v : b.toNat.isValidChar := Or.inl (by have := b.toNat_lt; omega)
  simp [Char.ofNat, v, Char.ofNatAux, Char.toNat]

theorem is_digit (b : UInt8) : (Char.ofNat b.toNat).isDigit = decide (digit b) := by
  have code : (Char.ofNat b.toNat).val.toNat = b.toNat := char_code b
  apply Bool.eq_iff_iff.mpr
  simp [Char.isDigit, UInt32.le_iff_toNat_le, code, digit]
  omega

theorem wide (b : UInt8) : (CPU.widen b).toNat = b.toNat := by simp [CPU.widen]

theorem ge48 (b : UInt8) : 48 ≤ CPU.widen b ↔ 48 ≤ b.toNat := by
  rw [BitVec.le_def, wide]; rfl

theorem ge58 (b : UInt8) : 58 ≤ CPU.widen b ↔ 58 ≤ b.toNat := by
  rw [BitVec.le_def, wide]; rfl

theorem bySub (b : UInt8) : 10 ≤ CPU.widen b - 48 ↔ ¬ digit b := by
  rw [BitVec.le_def, BitVec.toNat_sub, wide]
  change 10 ≤ (2^64 - 48 + b.toNat) % 2^64 ↔ _
  have := b.toNat_lt
  unfold digit
  omega

theorem pos_step {b : UInt8} (sub : b :: xs <:+ line) :
    pos line (b :: xs) + 1 = pos line xs := by
  have := sub.length_le
  rw [List.length_cons] at this
  unfold pos
  rw [List.length_cons, show line.length - xs.length = line.length - (xs.length + 1) + 1 by omega,
    BitVec.ofNat_add]
  rfl

theorem readAt (ok : LineOK line) (h : Prepared w line s n) (sub : xs <:+ line) :
    mask (pos line xs) = pos line xs ∧ s.read (pos line xs) = xs.headD 0 := by
  obtain ⟨left, rfl⟩ := sub
  have bound := ok.bound
  unfold capacity at bound
  simp [pos] at *
  refine ⟨small_mask (by omega), ?_⟩
  have read := h.buffer left.length (by simp)
  rw [Nat.zero_add] at read
  rw [read]
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  cases xs <;> simp

structure Reading (w : Spec.Workspace) (line : List UInt8) (s : CPU.State) : Prop
    extends Prepared w line s where
  ten : s.get .X0 = 10
  cutoff : s.get .X20 = 6553
  link : s.get .X30 = pc%L.firstChar_28

def saved := [XReg.X0, .X20, .X30, .X9, .X11, .X24, .X13, .X7]

theorem Reading.put (h : Reading w line s) (r : XReg) (v : Word) (free : r ∉ saved) :
    Reading w line (s.put r v) := by
  have keep : ∀ q ∈ saved, (s.put r v).get q = s.get q := by
    intro q hq
    rw [get_put, ite_eq_right (by rintro rfl; contradiction)]
  refine ⟨h.toPrepared.keep rfl ?_, (keep _ (by decide)).trans h.ten,
    (keep _ (by decide)).trans h.cutoff, (keep _ (by decide)).trans h.link⟩
  intro q hq
  exact keep q (List.mem_append_right [XReg.X0, .X20, .X30] hq)

theorem Reading.cmp (h : Reading w line s) (r : XReg) (v : Word) :
    Reading w line (compared s r v) :=
  ⟨h.toPrepared.keep rfl (fun _ _ => rfl), h.ten, h.cutoff, h.link⟩

private theorem update {b : UInt8} (_le : n < 6553) (d : digit b) :
    BitVec.ofNat 64 n * 10 + CPU.widen b - 48 =
      BitVec.ofNat 64 (10 * n + (b.toNat - 48)) := by
  rw [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, wide]
  change (2^64 - 48 + (((n % 2^64 * 10) % 2^64 + b.toNat) % 2^64)) % 2^64 =
    (10 * n + (b.toNat - 48)) % 2^64
  unfold digit at d
  omega

private theorem accumulate (h : Reading w line s) (lo : n < 6553)
    {b : UInt8} (d : digit b) (sub : b :: xs <:+ line)
    (value : s.get .X17 = .ofNat 64 n) (cursor : s.get .X4 = pos line (b :: xs))
    (head : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ t, Reading w line t ∧ t.get .X17 = .ofNat 64 (10 * n + (b.toNat - 48)) ∧
      t.get .X4 = pos line xs ∧ t.get .X19 = pos line xs ∧
      exec (gas + 4) pc%L.lineDigit s = exec gas pc%L.lineSpace t := by
  rw [more (step%L.lineDigit _), value, h.ten, head, more (step%L.lineDigit_4 _), get_put, ite_eq_left rfl,
    update lo d, more (step%L.lineDigit_8 _)]
  let t := (s.put .X17 (.ofNat 64 n * 10 + CPU.widen b)).put .X17
    (.ofNat 64 (10 * n + (b.toNat - 48)))
  have ht : Reading w line t := (h.put .X17 _ (by decide)).put .X17 _ (by decide)
  have next : t.get .X4 + 1 = pos line xs := by
    simp [t, get_put, cursor]
    exact pos_step sub
  rw [next, more (step%L.lineDigit_12 _), get_put, ite_eq_left rfl]
  refine ⟨_, ((ht.put .X4 _ (by decide)).put .X19 _ (by decide)), ?_, ?_, ?_, rfl⟩ <;>
    simp [t, get_put]

private theorem peek (ok : LineOK line) (h : Reading w line s)
    (sub : xs <:+ line) (cursor : s.get .X4 = pos line xs) (gas : Nat) :
    ∃ t, Reading w line t ∧ t.get .X17 = s.get .X17 ∧ t.get .X19 = s.get .X19 ∧
      t.get .X4 = pos line xs ∧ t.get .X1 = CPU.widen (xs.headD 0) ∧
      exec (gas + 4) pc%L.lineSpace s = exec gas (if xs.headD 0 = 32 then pc%L.lineSpace_16 else pc%L.lineLimit) t := by
  obtain ⟨small, read⟩ := readAt ok h.toPrepared sub
  rw [more (step%L.lineSpace _), cursor, small, more (step%L.lineSpace_4 _), get_put, ite_eq_left rfl,
    show (s.put .X27 (pos line xs)).read (pos line xs) = xs.headD 0 from read,
    more (step%L.lineSpace_8 _), more (step%L.lineSpace_12 _)]
  let u := (s.put .X27 (pos line xs)).put .X1 (CPU.widen (xs.headD 0))
  have hu : Reading w line u := (h.put .X27 _ (by decide)).put .X1 _ (by decide)
  refine ⟨_, hu.cmp .X1 32, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try solve | simp [get_compared, u, get_put, cursor]
  have widen : CPU.widen (xs.headD 0) = 32 ↔ xs.headD 0 = 32 := by
    rw [← BitVec.toNat_inj, wide, ← UInt8.toNat_inj]; rfl
  simp only [u, compared, get_put, ite_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    ne_eq, widen, ite_not]

private theorem below_limit (value : s.get .X17 = .ofNat 64 n) (bound : n ≤ 65529)
    (cutoff : s.get .X20 = 6553) (gas : Nat) :
    exec (gas + 2) pc%L.lineLimit s =
      exec gas (if n < 6553 then pc%L.lineLimit_8 else pc%L.lineNumberEnd) (compared s .X17 (s.get .X20)) := by
  rw [more (step%L.lineLimit _), BitVec.shiftLeft_zero, more (step%L.lineLimit_4 _)]
  have lt : 6553 ≤ BitVec.ofNat 64 n ↔ ¬n < 6553 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat]
    change 6553 ≤ n % 2^64 ↔ _
    omega
  simp only [compared, value, cutoff, decide_eq_true_eq, lt, ite_not]

private theorem next_digit (h : Reading w line s) {b : UInt8}
    (head : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ t, Reading w line t ∧ t.get .X17 = s.get .X17 ∧ t.get .X19 = s.get .X19 ∧
      t.get .X4 = s.get .X4 ∧ t.get .X1 = CPU.widen b ∧
      exec (gas + 3) pc%L.lineLimit_8 s = exec gas (if digit b then pc%L.lineDigit else pc%L.lineNumberEnd) t := by
  rw [more (step%L.lineLimit_8 _), head, more (step%L.lineLimit_12 _), more (step%L.lineLimit_16 _)]
  refine ⟨_, (h.put .X5 (CPU.widen b - 48) (by decide)).cmp .X5 10, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try solve | simp [get_compared, get_put, head]
  simp only [compared, get_put, ite_true, Bool.not_eq_true', decide_eq_false_iff_not,
    bySub, Classical.not_not]

theorem space_char (b : UInt8) :
    Char.ofNat b.toNat = ' ' ↔ b = 32 := by
  constructor
  · intro eq
    apply UInt8.toNat_inj.mp
    rw [← char_code b, eq]; rfl
  · rintro rfl; rfl

theorem token_digit (b : UInt8) : (Spec.Token.char (Char.ofNat b.toNat)).digit? =
    if digit b then some (b.toNat - 48) else none := by
  rw [Spec.Token.digit?, char_code, is_digit]
  simp only [decide_eq_true_eq]
  rfl

private theorem at_space (n : Nat) (xs last : List UInt8) :
    Spec.lineNumber.readMore n (tokens (32 :: xs)) (tokens last) =
      Spec.lineNumber.readMore n (tokens xs) (tokens last) := by
  change Spec.lineNumber.readMore n (.char ' ' :: tokens xs) (tokens last) = _
  rw [Spec.lineNumber.readMore]
  split
  · rw [Spec.lineNumber.readMore.eq_def, ite_eq_left (by assumption)]
  · rfl

private theorem after_spaces (xs last : List UInt8) (first : xs.headD 0 ≠ 32) (n : Nat) :
    Spec.lineNumber.readMore n (tokens xs) (tokens last) =
      if n < 6553 ∧ digit (xs.headD 0) then
        Spec.lineNumber.readMore (10 * n + ((xs.headD 0).toNat - 48))
          (tokens xs.tail) (tokens xs.tail)
      else (n, tokens last) := by
  cases xs with
  | nil =>
    rw [ite_eq_right (fun h => absurd h.2 (by decide))]
    change Spec.lineNumber.readMore n [] _ = _
    rw [Spec.lineNumber.readMore]; split <;> rfl
  | cons b bs =>
    have ne := mt (space_char b).mp first
    change Spec.lineNumber.readMore n (.char (Char.ofNat b.toNat) :: tokens bs) _ =
      if n < 6553 ∧ digit b then _ else _
    rw [Spec.lineNumber.readMore]
    by_cases hn : n ≥ 6553
    · rw [ite_eq_left hn, ite_eq_right (by omega)]
    rw [ite_eq_right hn]
    rw [token_digit]
    by_cases d : digit b
    · rw [ite_eq_left d, ite_eq_left (And.intro (by omega) d)]; rfl
    · rw [ite_eq_right d, ite_eq_right (fun h => d h.2)]
    · simp [ne]

def hasDigit (code : Spec.Code) := (Spec.spaces code).head?.any (·.digit?.isSome)

private theorem next_is_digit (xs : List UInt8) (first : xs.headD 0 ≠ 32) :
    hasDigit (tokens xs) = decide (digit (xs.headD 0)) := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    have ne := mt (space_char b).mp first
    change hasDigit (.char (Char.ofNat b.toNat) :: tokens bs) = decide (digit b)
    rw [hasDigit, Spec.spaces, List.dropWhile_cons_of_neg (by simp [ne])]
    simp only [List.head?_cons, Option.any_some, token_digit]
    split <;> simp_all

def Read (w : Spec.Workspace) (line origin : List UInt8) (answer : Nat × Spec.Code)
    (budget : Nat) (run : Outcome) : Prop :=
  ∃ (value : Nat) (last : List UInt8) (t : CPU.State) (b : UInt8) (g : Nat),
    answer = (value, tokens last) ∧ value ≤ 65529 ∧ last <:+ origin ∧
    Reading w line t ∧ t.get .X17 = BitVec.ofNat 64 value ∧ t.get .X19 = pos line last ∧
    t.get .X1 = CPU.widen b ∧ hasDigit (tokens last) = decide (digit b) ∧
    budget ≤ g ∧ run = exec g pc%L.firstChar_28 t

private theorem returned (h : Reading w line s) {last : List UInt8}
    (value : s.get .X17 = .ofNat 64 n) (bound : n ≤ 65529)
    (cursor : s.get .X19 = pos line last) (sub : last <:+ origin) {b : UInt8}
    (byte : s.get .X1 = CPU.widen b) (flag : hasDigit (tokens last) = decide (digit b))
    (budget : Nat) (enough : budget < gas) :
    Read w line origin (n, tokens last) budget (exec gas pc%L.lineNumberEnd s) := by
  obtain ⟨g, rfl⟩ := splitGas gas 1
  refine ⟨_, _, s, b, g, rfl, bound, sub, h, value, cursor, byte, flag, by omega, ?_⟩
  rw [more (step%L.lineNumberEnd _), CPU.returnPC, h.link]
  rfl

/-- At each iteration X19 denotes the suffix the spec calls afterDigit.
Only a further digit commits the intervening spaces. A provisional
value of 6553 or larger prevents consumption of another digit. -/
private theorem read_more (ok : LineOK line) (start : origin <:+ line) (xs last : List UInt8)
    (sub : xs <:+ origin) (tail : last <:+ origin) (same : hasDigit (tokens last) = hasDigit (tokens xs))
    (h : Reading w line s) (value : s.get .X17 = .ofNat 64 n) (bound : n ≤ 65529)
    (cursor : s.get .X4 = pos line xs) (after : s.get .X19 = pos line last)
    (budget : Nat) (enough : budget + xs.length * 13 + 10 ≤ gas) :
    Read w line origin (Spec.lineNumber.readMore n (tokens xs) (tokens last)) budget (exec gas pc%L.lineSpace s) := by
  induction xs generalizing s n last gas
  all_goals
    obtain ⟨fuel, rfl⟩ := splitGas gas 4
    obtain ⟨u, hu, result, keep, pos', byte, run⟩ := peek ok h (sub.trans start) cursor fuel
    rw [run]
    have v := result.trans value
    have savedPos := keep.trans after
    split
    · rename_i space
      first
      | exact absurd space (by decide)
      | rename_i b bs ih
        change b = 32 at space
        subst b
        rw [at_space]
        obtain ⟨g, rfl⟩ := splitGas fuel 2
        rw [more (step%L.lineSpace_16 _), pos', pos_step (sub.trans start), more (step%L.lineSpace_20 _)]
        have tsub := (List.suffix_cons (32 : UInt8) bs).trans sub
        apply ih last tsub tail same (hu.put .X4 _ (by decide)) _ bound _ _ _
        · simpa [get_put] using v
        · simp [get_put]
        · simpa [get_put] using savedPos
        · simp only [List.length_cons] at enough; omega
    · rename_i nonspace
      have flag := same.trans (next_is_digit _ nonspace)
      obtain ⟨g, rfl⟩ := splitGas fuel 2
      rw [below_limit v bound hu.cutoff]
      split
      · rename_i low
        obtain ⟨k, rfl⟩ := splitGas g 3
        obtain ⟨t, ht, output, held, nextPos, head, go⟩ :=
          next_digit (hu.cmp .X17 (u.get .X20)) byte k
        rw [go]
        split
        · rename_i d
          first
          | exact absurd d (by decide)
          | rename_i b bs ih
            rw [after_spaces _ _ nonspace, ite_eq_left ⟨low, d⟩]
            have tsub := (List.suffix_cons b bs).trans sub
            change digit b at d
            obtain ⟨j, rfl⟩ := splitGas k 4 (by simp only [List.length_cons] at enough; omega)
            obtain ⟨z, hz, val, curr, saved, eq⟩ :=
              accumulate ht low d (sub.trans start) (output.trans v) (nextPos.trans pos') head j
            rw [eq]
            have limit : 10 * n + (b.toNat - 48) ≤ 65529 := by unfold digit at d; omega
            exact ih bs tsub tsub rfl hz val limit curr saved
              (by simp only [List.length_cons] at enough; omega)
        · rename_i noDigit
          rw [after_spaces _ _ nonspace, ite_eq_right (fun a => noDigit a.2)]
          exact returned ht (output.trans v) bound (held.trans savedPos) tail head flag _ (by omega)
      · rename_i high
        rw [after_spaces _ _ nonspace, ite_eq_right (fun a => high a.1)]
        exact returned (hu.cmp .X17 (u.get .X20)) v bound savedPos tail byte flag _ (by omega)

/-- Execute BL, read the initial digit, and continue until the exact
suffix and value used by the source parser have been recovered. -/
theorem number (ok : LineOK line) (h : Prepared w line s) {b : UInt8}
    (d : digit b) (sub : b :: xs <:+ line) (cursor : s.get .X4 = pos line (b :: xs))
    (byte : s.get .X1 = CPU.widen b) (budget : Nat)
    (enough : budget + xs.length * 13 + 18 ≤ gas) :
    Read w line (b :: xs) (Spec.lineNumber.readMore (b.toNat - 48) (tokens xs) (tokens xs))
      budget (exec gas pc%L.firstChar_24 s) := by
  obtain ⟨g, rfl⟩ := splitGas gas 8
  rw [more (step%L.firstChar_24 _), more (step%L.readLineNumber _), more (step%L.readLineNumber_4 _), more (step%L.readLineNumber_8 _)]
  let t := (((s.put .X30 pc%L.firstChar_28).put .X17 0).put .X0 10).put .X20 6553
  have ht : Reading w line t := by
    refine ⟨h.keep rfl ?_, ?_, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [t, get_put]
    all_goals simp [t, get_put]
  obtain ⟨u, hu, value, next, saved, eq⟩ :=
    accumulate ht (n := 0) (by decide) d sub (by simp [t, get_put])
      (by simp [t, get_put, cursor]) (by simp [t, get_put, byte]) g
  rw [eq]
  simp only [Nat.mul_zero, Nat.zero_add] at value
  have tsub := List.suffix_cons b xs
  exact read_more ok sub xs xs tsub tsub rfl hu value (by unfold digit at d; omega)
    next saved budget (by omega)

end Reader
end_images

end GWBasic.Proofs.Interactive.Entry
