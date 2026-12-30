import GWBasic.Proofs.Text.StoreRegion

/-! The three walks over a token stream use different registers, but
all skip exactly one numeric payload after reading its tag. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

both_images

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

def width (b : UInt8) : Nat := if b = 28 then 2 else if b = 29 then 4 else if b = 31 then 8 else 0

def tag (t : Spec.Token) := (tokenBytes t).headD 0

variable {body : Spec.Code} {t : Spec.Token}

theorem printable_byte {c : Char} (h : Printable c) :
    c.toNat.toUInt8.toNat = c.toNat := by
  unfold Printable at h
  change c.toNat % 256 = _
  omega

theorem tag_ok (ok : CodeOK (t :: body)) :
    tag t ≠ 0 ∧ (tokenBytes t).length = 1 + width (tag t) ∧
      (tag t = 32 ↔ t = .char ' ') := by
  cases t with
  | char c =>
    have h := ok c (by simp)
    have eq := printable_byte h
    unfold Printable at h
    change c.toNat.toUInt8 ≠ 0 ∧ 1 = 1 + width c.toNat.toUInt8 ∧
      (c.toNat.toUInt8 = 32 ↔ Spec.Token.char c = .char ' ')
    generalize hb : c.toNat.toUInt8 = b at *
    have clear : ∀ b : UInt8, 32 ≤ b.toNat → b ≠ 0 ∧ b ≠ 28 ∧ b ≠ 29 ∧ b ≠ 31 := by decide +kernel
    obtain ⟨nz, this⟩ := clear b (eq.symm ▸ h.1)
    refine ⟨nz, by simp [width, this.1, this.2.1, this.2.2], ?_⟩
    constructor
    · intro space
      have code : c.toNat = 32 := by rw [← eq, space]; rfl
      rw [← Char.ofNat_toNat c, code]
    · rintro ⟨⟩; exact hb.symm
  | keyword k => cases k <;> decide +kernel
  | numeric v =>
    cases v <;> simp [tag, tokenBytes, Spec.Value.kind, valueBytes, littleEndian, width]
  | _ => decide

theorem CodeOK.tail (h : CodeOK (t :: body)) : CodeOK body := h.sub (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem first_zero (ok : CodeOK body) :
    CPU.widen ((afterSpaces (body.flatMap tokenBytes)).headD 0) = 0 ↔
      (Spec.spaces body).isEmpty := by
  induction body with
  | nil => exact iff_of_true rfl rfl
  | cons t body ih =>
    obtain ⟨ne, len, space⟩ := tag_ok ok
    by_cases h : t = .char ' '
    · subst t
      simpa [Spec.spaces, tokenBytes, afterSpaces] using ih ok.tail
    have nonspace := mt space.mp h
    unfold tag at ne nonspace
    rw [Spec.spaces, List.dropWhile_cons, ite_eq_right (by simpa using h),
        List.flatMap_cons]
    cases eq : tokenBytes t with
    | nil => rw [eq, List.length_nil] at len; omega
    | cons b bs =>
      rw [eq, List.headD_cons] at ne nonspace
      have nz : CPU.widen b ≠ 0 := mt (Scan.byte_eq (b := b) (v := 0)).mp ne
      simp [afterSpaces, nonspace]
      exact nz

structure Walk (pc : Int64) (ptr tmp : XReg) : Prop where
  diff : ptr ≠ tmp
  addr : ptr ≠ .X27
  fetch : ∀ gas s, exec (gas+3) pc s = exec gas (pc+12)
    (((s.put .X27 (mask (s.get ptr))).put tmp (CPU.widen (s.read (mask (s.get ptr))))).put
      ptr (s.get ptr + 1))
  integer : ∀ gas s, exec (gas+2) (pc+12) s =
    exec gas (if !(s.get tmp == 28) then pc+28 else pc+20) (compared s tmp 28)
  two : ∀ gas s, exec (gas+2) (pc+20) s = exec gas pc (s.put ptr (s.get ptr + 2))
  single : ∀ gas s, exec (gas+2) (pc+28) s =
    exec gas (if !(s.get tmp == 29) then pc+44 else pc+36) (compared s tmp 29)
  four : ∀ gas s, exec (gas+2) (pc+36) s = exec gas pc (s.put ptr (s.get ptr + 4))
  double : ∀ gas s, exec (gas+2) (pc+44) s =
    exec gas (if !(s.get tmp == 31) then pc+60 else pc+52) (compared s tmp 31)
  eight : ∀ gas s, exec (gas+2) (pc+52) s = exec gas pc (s.put ptr (s.get ptr + 8))
  other : ∀ gas s, exec (gas+2) (pc+60) s =
    exec gas (if !(s.get tmp == 0) then pc else pc+68) (compared s tmp 0)

verify_pc L.skipTail .. L.skipOther_4
verify_pc L.seekNext .. L.seekOther_4
verify_pc L.pastOldLine .. L.pastOther_4

theorem skipTail : Walk pc%L.skipTail .X4 .X1 := by
  constructor
  · decide
  · decide
  · intro gas s
    store_pc L.skipTail .. L.skipTail_8
    simp [get_put, read_put]
  · intro gas s; exact (more (gas := gas+1) (step%L.skipTail_12 s)).trans (more (step%L.skipTail_16 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.skipTail_20 s)).trans (more (step%L.skipTail_24 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.skipSingle s)).trans (more (step%L.skipSingle_4 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.skipSingle_8 s)).trans (more (step%L.skipSingle_12 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.skipDouble s)).trans (more (step%L.skipDouble_4 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.skipDouble_8 s)).trans (more (step%L.skipDouble_12 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.skipOther s)).trans (more (step%L.skipOther_4 _))

theorem seekNext : Walk pc%L.seekNext .X10 .X20 := by
  constructor
  · decide
  · decide
  · intro gas s
    store_pc L.seekNext .. L.seekNext_8
    simp [get_put, read_put]
  · intro gas s; exact (more (gas := gas+1) (step%L.seekNext_12 s)).trans (more (step%L.seekNext_16 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.seekNext_20 s)).trans (more (step%L.seekNext_24 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.seekSingle s)).trans (more (step%L.seekSingle_4 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.seekSingle_8 s)).trans (more (step%L.seekSingle_12 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.seekDouble s)).trans (more (step%L.seekDouble_4 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.seekDouble_8 s)).trans (more (step%L.seekDouble_12 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.seekOther s)).trans (more (step%L.seekOther_4 _))

theorem pastOldLine : Walk pc%L.pastOldLine .X2 .X20 := by
  constructor
  · decide
  · decide
  · intro gas s
    store_pc L.pastOldLine .. L.pastOldLine_8
    simp [get_put, read_put]
  · intro gas s; exact (more (gas := gas+1) (step%L.pastOldLine_12 s)).trans (more (step%L.pastOldLine_16 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.pastOldLine_20 s)).trans (more (step%L.pastOldLine_24 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.pastSingle s)).trans (more (step%L.pastSingle_4 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.pastSingle_8 s)).trans (more (step%L.pastSingle_12 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.pastDouble s)).trans (more (step%L.pastDouble_4 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.pastDouble_8 s)).trans (more (step%L.pastDouble_12 _))
  · intro gas s; exact (more (gas := gas+1) (step%L.pastOther s)).trans (more (step%L.pastOther_4 _))

namespace Walk

variable {pc : Int64} {ptr tmp : XReg} {s : CPU.State} {b : UInt8} {i : Nat}

private theorem peek (walk : Walk pc ptr tmp) (gas : Nat) (small : i < 65536)
    (pos : s.get ptr = .ofNat 64 i) (head : s.read (.ofNat 64 i) = b) :
    ∃ a : CPU.State, exec (gas+3) pc s = exec gas (pc+12) a ∧
      Frame s a [ptr, tmp, .X27] ∧ a.get ptr = .ofNat 64 (i+1) ∧ a.get tmp = CPU.widen b := by
  rw [walk.fetch]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · exact ((Frame.refl.put (by simp)).put (by simp)).put (by simp)
  · rw [get_put, ite_eq_left rfl, pos, BitVec.ofNat_add]; rfl
  · rw [get_put, ite_eq_right walk.diff, get_put, ite_eq_left rfl, pos, small_mask small, head]

private theorem skip (walk : Walk pc ptr tmp) (gas : Nat)
    (pos : s.get ptr = .ofNat 64 i) (val : s.get tmp = CPU.widen b) :
    ∃ g a, gas ≤ g ∧ exec (gas+8) (pc+12) s = exec g (if b = 0 then pc+68 else pc) a ∧
      Frame s a [ptr, tmp, .X27] ∧ a.get ptr = .ofNat 64 (i+width b) := by
  have cmp (v : UInt8) : (!(s.get tmp == CPU.widen v)) = true ↔ b ≠ v := by
    simp [val, beq_eq_false_iff_ne, Scan.byte_eq]
  have cmp28 : (!(s.get tmp == 28)) = true ↔ b ≠ 28 := cmp 28
  have cmp29 : (!(s.get tmp == 29)) = true ↔ b ≠ 29 := cmp 29
  have cmp31 : (!(s.get tmp == 31)) = true ↔ b ≠ 31 := cmp 31
  have cmp0 : (!(s.get tmp == 0)) = true ↔ b ≠ 0 := cmp 0
  rw [walk.integer]
  by_cases a : b = 28
  · subst b
    rw [ite_eq_right (by rw [cmp28]; simp), walk.two, ite_eq_right (by decide)]
    refine ⟨_, _, Nat.le_add_right _ _, rfl, Frame.refl.cmp.put (by simp), ?_⟩
    rw [get_put, ite_eq_left rfl, get_compared, pos, BitVec.ofNat_add]; rfl
  rw [ite_eq_left (cmp28.mpr a), walk.single, get_compared]
  by_cases d : b = 29
  · subst b
    rw [ite_eq_right (by rw [cmp29]; simp), walk.four, ite_eq_right (by decide)]
    refine ⟨_, _, Nat.le_add_right _ _, rfl, Frame.refl.cmp.cmp.put (by simp), ?_⟩
    rw [get_put, ite_eq_left rfl, get_compared, get_compared, pos, BitVec.ofNat_add]; rfl
  rw [ite_eq_left (cmp29.mpr d), walk.double, get_compared, get_compared]
  by_cases e : b = 31
  · subst b
    rw [ite_eq_right (by rw [cmp31]; simp), walk.eight, ite_eq_right (by decide)]
    refine ⟨_, _, Nat.le_refl _, rfl, Frame.refl.cmp.cmp.cmp.put (by simp), ?_⟩
    rw [get_put, ite_eq_left rfl, get_compared, get_compared, get_compared, pos, BitVec.ofNat_add]; rfl
  rw [ite_eq_left (cmp31.mpr e), walk.other, get_compared, get_compared, get_compared]
  simp only [cmp0, ne_eq, ite_not]
  exact ⟨_, _, Nat.le_refl _, rfl, Frame.refl.cmp.cmp.cmp.cmp, by simp only [width, a, d, e,
    ite_false, Nat.add_zero, get_compared, pos]⟩

theorem run (walk : Walk pc ptr tmp) (ok : CodeOK body) (gas reserve : Nat)
    (budget : reserve + 11 + 11 * (body.flatMap tokenBytes).length ≤ gas)
    (fits : i + (body.flatMap tokenBytes).length < 65536)
    (pos : s.get ptr = .ofNat 64 i) (buf : bytesAt s i (body.flatMap tokenBytes ++ [0])) :
    ∃ g a, reserve ≤ g ∧ exec gas pc s = exec g (pc+68) a ∧
      Frame s a [ptr, tmp, .X27] ∧ a.get ptr = .ofNat 64 (i + (body.flatMap tokenBytes).length + 1) := by
  induction body generalizing i s gas with
  | nil =>
    obtain ⟨k, rfl⟩ := splitGas gas 11
    obtain ⟨u, read, fr, next, val⟩ := walk.peek (b := 0) (k+8) (by omega) pos (bytesAt.cons.mp buf).1
    obtain ⟨g, a, lo, step, keep, cursor⟩ := walk.skip k next val
    rw [ite_eq_left rfl] at step
    exact ⟨g, a, by omega, read.trans step, fr.trans keep, cursor⟩
  | cons t body ih =>
    have ⟨nz, len, _⟩ := tag_ok ok
    simp only [List.flatMap_cons, List.length_append, List.append_assoc] at fits budget buf ⊢
    obtain ⟨chunk, tail⟩ := bytesAt.append.mp buf
    have head : s.read (.ofNat 64 i) = tag t := by
      unfold tag
      cases eq : tokenBytes t with
      | nil => rw [eq, List.length_nil] at len; omega
      | cons b bs => rw [eq] at chunk; exact (bytesAt.cons.mp chunk).1
    obtain ⟨k, rfl⟩ := splitGas gas 11
    obtain ⟨u, read, fr, next, val⟩ := walk.peek (k+8) (by omega) pos head
    obtain ⟨g, v, lo, step, keep, cursor⟩ := walk.skip k next val
    rw [ite_eq_right nz] at step
    rw [Nat.add_assoc, ← len] at cursor
    obtain ⟨g', a, left, run, frame, last⟩ := ih ok.tail g (by omega) (by omega) cursor
      (tail.same (fr.trans keep).mem)
    exact ⟨g', a, left, read.trans (step.trans run), (fr.trans keep).trans frame,
      by rw [← Nat.add_assoc]; exact last⟩

end Walk

end_images

end GWBasic.Proofs.Interactive.Entry.Store
