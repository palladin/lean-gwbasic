import GWBasic.Proofs.Interactive.Digits

/-! Classify the raw line in both interpreters. The next instruction
either reports an invalid line number or enters the token scanner. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images
namespace Reader

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {s : CPU.State} {line xs : List UInt8} {w : Spec.Workspace}
  {i n gas : Nat} {b : UInt8}

private theorem printable (ok : LineOK line) : line.takeWhile (· != 0) = line := by
  induction line with
  | nil => rfl
  | cons b xs ih =>
    have nz : (b != 0) = true := by
      have := (ok.printable b (by simp)).1
      simp only [bne_iff_ne]
      rintro rfl
      exact absurd this (by decide)
    have tail : LineOK xs :=
      ⟨Nat.le_of_succ_le ok.bound, fun a ha => ok.printable a (List.mem_cons_of_mem _ ha)⟩
    rw [List.takeWhile_cons_of_pos (p := fun c : UInt8 => c != 0) nz, ih tail]

private theorem text_input (ok : LineOK line) (shape : line = List.replicate i 32 ++ b :: xs)
    (first : b ≠ 32) :
    ((line.takeWhile (· != 0)).map (Char.ofNat ·.toNat)).dropWhile (· == ' ') =
      chars (b :: xs) := by
  rw [printable ok, shape, List.map_append, List.map_replicate]
  rw [List.dropWhile_append_of_pos, List.map_cons,
    List.dropWhile_cons_of_neg (by simp [space_char, first])]
  · rfl
  · intro a ha
    obtain rfl := (List.mem_replicate.mp ha).2
    rfl

/-- An edit consumes at most one separating space. Additional spaces
are part of the text GW-BASIC will reproduce when listing the line. -/
def body (last : List UInt8) := if last.headD 0 = 32 then last.tail else last

theorem body_suffix (last : List UInt8) : body last <:+ last := by
  unfold body
  split
  · exact List.tail_suffix _
  · exact List.suffix_refl _

private theorem leading (last : List UInt8) :
    (if (chars last).head? == some ' ' then (chars last).tail else chars last) = chars (body last) := by
  cases last with
  | nil => rfl
  | cons b xs =>
    by_cases h : b = 32
    · subst b; rfl
    · simp [chars, body, List.headD, space_char, h]

def edit (n : Nat) (bs : List UInt8) :=
  Spec.Tokenizer.input (fun ts => .edit ⟨n, ts, Spec.Tokenizer.listing (chars bs) reservedWords⟩) (chars bs) reservedWords

theorem direct_source (ok : LineOK line) (shape : line = List.replicate i 32 ++ b :: xs)
    (first : b ≠ 32) (out : ¬ digit b) :
    Spec.parseInput line reservedWords = Spec.Tokenizer.input .direct (chars (b :: xs)) reservedWords := by
  have num : Spec.lineNumber (tokens (b :: xs)) = none := by
    change Spec.lineNumber (.char (Char.ofNat b.toNat) :: tokens xs) = _
    simp [Spec.lineNumber, token_digit, out]
  unfold Spec.parseInput
  rw [text_input ok shape first]
  unfold tokens at num
  simp only [num]
  rfl

theorem numbered_source (ok : LineOK line) (shape : line = List.replicate i 32 ++ b :: xs)
    (first : b ≠ 32) (d : digit b) {last}
    (read : Spec.lineNumber.readMore (b.toNat - 48) (tokens xs) (tokens xs) = (n, tokens last))
    (sub : last <:+ b :: xs) :
    Spec.parseInput line reservedWords = if hasDigit (tokens last) then .invalid else edit n (body last) := by
  have num : Spec.lineNumber (tokens (b :: xs)) = some (n, tokens last) := by
    change Spec.lineNumber (.char (Char.ofNat b.toNat) :: tokens xs) = _
    simp [Spec.lineNumber, token_digit, d, read]
  have drop : (chars (b :: xs)).drop ((chars (b :: xs)).length - (tokens last).length) =
      chars last := by
    simp only [chars, tokens, List.length_map, ← List.map_drop]
    rw [← List.suffix_iff_eq_drop.mp sub]
  unfold Spec.parseInput
  rw [text_input ok shape first]
  unfold tokens at num drop
  simp only [num, drop, leading]
  rfl

private theorem prepared_compare (h : Prepared w line s) (x : Word) :
    Prepared w line (compared s .X1 x) :=
  h.keep rfl (fun _ _ => rfl)

private theorem cmp_ge (s : CPU.State) (x : Word) :
    (compared s .X1 x).ge = decide (x ≤ s.get .X1) := rfl

private theorem test_first (h : Prepared w line s) (byte : s.get .X1 = CPU.widen b)
    (gas : Nat) :
    ∃ t g, Prepared w line t ∧ t.get .X4 = s.get .X4 ∧ t.get .X1 = CPU.widen b ∧
      gas ≤ g ∧ exec (gas + 4) pc%L.firstChar_8 s = exec g (if digit b then pc%L.firstChar_24 else pc%L.directInput) t := by
  rw [more (step%L.firstChar_8 _), more (step%L.firstChar_12 _)]
  by_cases lo : 48 ≤ b.toNat
  · have ge : (compared s .X1 48).ge = true := decide_eq_true (by rw [byte]; exact (ge48 b).mpr lo)
    rw [ge, ite_eq_right (by decide), more (step%L.firstChar_16 _), more (step%L.firstChar_20 _)]
    refine ⟨_, gas, prepared_compare (prepared_compare h 48) 58, rfl, byte, Nat.le_refl _, ?_⟩
    simp only [cmp_ge, get_compared, byte, decide_eq_true_eq, ge58, digit, lo, true_and]
    split <;> split <;> first | rfl | omega
  · have ge : (compared s .X1 48).ge = false :=
      decide_eq_false (by rw [byte]; exact mt (ge48 b).mp lo)
    rw [ge, ite_eq_left (by decide), ite_eq_right (fun d => lo d.1)]
    exact ⟨_, gas+2, prepared_compare h 48, rfl, byte, by omega, rfl⟩

private theorem test_next (h : Reading w line s) (byte : s.get .X1 = CPU.widen b)
    (gas : Nat) :
    ∃ t g, Reading w line t ∧ t.get .X17 = s.get .X17 ∧ t.get .X19 = s.get .X19 ∧
      gas ≤ g ∧ exec (gas + 4) pc%L.firstChar_28 s = exec g (if digit b then pc%L.syntax else pc%L.lineNumberReady) t := by
  rw [more (step%L.firstChar_28 _), more (step%L.firstChar_32 _)]
  by_cases lo : 48 ≤ b.toNat
  · have ge : (compared s .X1 48).ge = true := decide_eq_true (by rw [byte]; exact (ge48 b).mpr lo)
    rw [ge, ite_eq_right (by decide), more (step%L.firstChar_36 _), more (step%L.firstChar_40 _)]
    refine ⟨_, gas, (h.cmp .X1 48).cmp .X1 58, rfl, rfl, Nat.le_refl _, ?_⟩
    simp only [cmp_ge, get_compared, byte, Bool.not_eq_true', decide_eq_false_iff_not,
      ge58, digit, lo, true_and]
    split <;> split <;> first | rfl | omega
  · have ge : (compared s .X1 48).ge = false :=
      decide_eq_false (by rw [byte]; exact mt (ge48 b).mp lo)
    rw [ge, ite_eq_left (by decide), ite_eq_right (fun d => lo d.1)]
    exact ⟨_, gas+2, h.cmp .X1 48, rfl, rfl, by omega, rfl⟩

private def reread (s : CPU.State) (n : Nat) (line last : List UInt8) :=
  let p := pos line last
  let t := ((s.put .X7 (.ofNat 64 n)).put .X4 p).put .X27 p
  compared (t.put .X1 (CPU.widen (last.headD 0))) .X1 32

private theorem to_scanner (ok : LineOK line) (h : Prepared w line s)
    {last : List UInt8} (sub : last <:+ line)
    (value : s.get .X17 = .ofNat 64 n) (cursor : s.get .X19 = pos line last) (gas : Nat) :
    ∃ t g, Prepared w line t n ∧ t.get .X4 = pos line (body last) ∧ gas ≤ g ∧
      exec (gas + 7) pc%L.lineNumberReady s = exec g pc%L.directInput t := by
  obtain ⟨small, read⟩ := readAt ok h sub
  rw [more (step%L.lineNumberReady _), value, more (step%L.lineNumberReady_4 _), get_put, ite_eq_right (by decide),
    cursor, more (step%L.lineNumberReady_8 _), get_put, ite_eq_left rfl, small, more (step%L.lineNumberReady_12 _),
    get_put, ite_eq_left rfl]
  let p := pos line last
  let u := ((s.put .X7 (.ofNat 64 n)).put .X4 p).put .X27 p
  rw [show u.read p = last.headD 0 from read, more (step%L.lineNumberReady_16 _), more (step%L.lineNumberReady_20 _)]
  let t := reread s n line last
  have ready : Prepared w line t n := by
    refine ⟨h.toContext.withNumber rfl ?_ ?_, h.buffer.same rfl⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [t, reread, get_compared, get_put]
    · simp [t, reread, get_compared, get_put]
  have atPos : t.get .X4 = pos line last := by simp [t, reread, get_compared, get_put]
  have first : t.equal = true ↔ last.headD 0 = 32 := by
    change (u.put .X1 (CPU.widen (last.headD 0))).get .X1 == (32 : Word) ↔ _
    rw [beq_iff_eq, get_put, ite_eq_left rfl, ← BitVec.toNat_inj, wide, ← UInt8.toNat_inj]
    rfl
  change ∃ v g, _ ∧ _ ∧ _ ∧ exec (gas + 1) (if !t.equal then pc%L.directInput else pc%L.lineNumberReady_24) t = exec g pc%L.directInput v
  by_cases space : last.headD 0 = 32
  · rw [first.mpr space, ite_eq_right (by decide), more (step%L.lineNumberReady_24 _), atPos]
    refine ⟨t.put .X4 (pos line last + 1), gas, ready.keep rfl ?_, ?_, Nat.le_refl _, rfl⟩
    · intro r hr
      rw [get_put, ite_eq_right (by rintro rfl; revert hr; decide)]
    · rw [get_put, ite_eq_left rfl, body, ite_eq_left space]
      cases last with
      | nil => contradiction
      | cons => exact pos_step sub
  · have ne := Bool.eq_false_iff.mpr (mt first.mp space)
    rw [ne, ite_eq_left (by decide), body, ite_eq_right space]
    exact ⟨t, gas+1, ready, atPos, by omega, rfl⟩

/-- A conservative instruction budget at either exit of the reader.
A further input byte can account for at most 13 silent instructions. -/
def available := quota - (13 * capacity + 56)

/-- The scanner will use X4 as its starting index. X7 distinguishes
a direct command from a line in program memory. -/
inductive Classified (w : Spec.Workspace) (line : List UInt8) :
    Spec.Input → Outcome → Prop where
  | direct {s g text} (work : Prepared w line s) (sub : text <:+ line)
      (cursor : s.get .X4 = pos line text) (enough : available ≤ g) :
      Classified w line (Spec.Tokenizer.input .direct (chars text) reservedWords) (exec g pc%L.directInput s)
  | numbered {s g text n} (work : Prepared w line s n) (bound : n ≤ 65529)
      (sub : text <:+ line) (cursor : s.get .X4 = pos line text) (enough : available ≤ g) :
      Classified w line (edit n text) (exec g pc%L.directInput s)
  | invalid {s g} (work : Prepared w line s) (enough : available ≤ g) :
      Classified w line .invalid (exec g pc%L.syntax s)

/-- Classify every nonblank editor submission before tokenization.
The number, exact source suffix, and decision to reject an extra digit
come from the independent specification. -/
theorem classify (ok : LineOK line) (shape : line = List.replicate i 32 ++ b :: xs)
    (first : b ≠ 32) (h : Prepared w line s) (cursor : s.get .X4 = .ofNat 64 i)
    (byte : s.get .X1 = CPU.widen b) (enough : quota ≤ gas + i * 6 + initialCost) :
    Classified w line (Spec.parseInput line reservedWords) (exec gas pc%L.firstChar_8 s) := by
  have room := ok.bound
  rw [shape, List.length_append, List.length_replicate, List.length_cons] at room
  have budget : available + xs.length * 13 + 33 ≤ gas := by
    have large : 4000 ≤ quota := by decide
    unfold available capacity
    unfold capacity at room
    unfold initialCost at enough
    omega
  have origin : b :: xs <:+ line := shape.symm ▸ List.suffix_append (List.replicate i 32) _
  have addr : pos line (b :: xs) = .ofNat 64 i := by simp [pos, shape]
  obtain ⟨fuel, rfl⟩ := splitGas gas 4
  obtain ⟨u, g, hu, idx, head, minimum, go⟩ := test_first h byte fuel
  rw [go]
  have atStart := (idx.trans cursor).trans addr.symm
  split
  · rename_i d
    obtain ⟨value, last, t, c, k, answer, bound, sub, ht, val, after, char, flag, lower, run⟩ :=
      number (gas := g) ok hu d origin atStart head (available + 11) (by omega)
    rw [numbered_source ok shape first d answer sub, flag, run]
    obtain ⟨j, rfl⟩ := splitGas k 4
    obtain ⟨a, p, ha, num, held, left, step⟩ := test_next ht char j
    rw [step]
    by_cases extra : digit c
    · simp only [extra, decide_true, ite_true]
      exact .invalid ha.toPrepared (by omega)
    · simp only [extra, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨r, rfl⟩ := splitGas p 7
      obtain ⟨v, l, hv, start, le, toScan⟩ := to_scanner ok ha.toPrepared (sub.trans origin)
        (num.trans val) (held.trans after) r
      rw [toScan]
      exact .numbered hv bound ((body_suffix last).trans (sub.trans origin)) start (by omega)
  · rename_i d
    rw [direct_source ok shape first d]
    exact .direct hu origin atStart (by omega)

end Reader
end_images

end GWBasic.Proofs.Interactive.Entry
