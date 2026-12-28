import GWBasic.Spec.Session
import GWBasic.Proofs.AArch64.Correctness

/-! The representation at a prompt and the transfer of a complete input
line into page zero. The statement interpreter may reuse the remaining
scratch bytes once the command has been submitted. -/

namespace GWBasic.Proofs.Interactive

open GWBasic.Core
open GWBasic.AArch64 (Word mask)
open GWBasic.AArch64.CPU (State)

/-- The editor supplies printable ASCII within the BASIC line limit. -/
structure LineOK (line : List UInt8) : Prop where
  bound : line.length ≤ capacity
  printable : ∀ b ∈ line, 32 ≤ b.toNat ∧ b.toNat ≤ 126

theorem LineOK.empty : LineOK [] := ⟨Nat.zero_le _, by simp⟩

theorem LineOK.erase {line} (h : LineOK line) : LineOK line.dropLast :=
  ⟨Nat.le_trans (List.Sublist.length_le (List.dropLast_sublist line)) h.bound, fun b hb =>
    h.printable b (List.Sublist.subset (List.dropLast_sublist line) hb)⟩

theorem LineOK.append {line} {b : UInt8} (h : LineOK line) (room : line.length < capacity)
    (ok : 32 ≤ b.toNat ∧ b.toNat ≤ 126) : LineOK (line ++ [b]) := by
  constructor
  · simpa using Nat.succ_le_of_lt room
  · intro a ha
    rcases List.mem_append.mp ha with before | last
    · exact h.printable a before
    · obtain rfl := List.mem_singleton.mp last
      exact ok

def bytesAt (m : State) (start : Nat) (bs : List UInt8) : Prop :=
  ∀ i (h : i < bs.length), m.read (.ofNat 64 (start + i)) = bs[i]

theorem bytesAt.same {s t : State} {i xs} (h : bytesAt s i xs) (mem : t.mem = s.mem) :
    bytesAt t i xs := by
  intro j hj
  rw [State.read, mem]
  exact h j hj

private def putBytes (m : State) (start : Nat) (xs : List UInt8) :=
  (xs.zipIdx start).foldl (fun w (b, i) => w.write (.ofNat 64 i) b) m

private theorem offset_eq {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    mask (.ofNat 64 a) = mask (.ofNat 64 b) ↔ a = b := by
  rw [← BitVec.toNat_inj, mask, mask, BitVec.toNat_and, BitVec.toNat_and]
  change ((a % 2^64) &&& (2^16 - 1)) = ((b % 2^64) &&& (2^16 - 1)) ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem write_other (m : State) {a b : Nat} (ha : a < 65536)
    (hb : b < 65536) (ne : a ≠ b) (v : UInt8) :
    (m.write (.ofNat 64 a) v).read (.ofNat 64 b) = m.read (.ofNat 64 b) := by
  simp [State.write, State.read, Std.ExtHashMap.getElem?_insert, offset_eq ha hb, ne]

private theorem disjoint (m : State) (start : Nat) (xs : List UInt8)
    (fits : start + xs.length ≤ 65536) (i : Nat) (hi : i < 65536)
    (apart : i < start ∨ start + xs.length ≤ i) :
    (putBytes m start xs).read (.ofNat 64 i) = m.read (.ofNat 64 i) := by
  induction xs generalizing m start with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at fits apart
    change (putBytes (m.write (.ofNat 64 start) b) (start + 1) bs).read _ = _
    rw [ih _ _ (by omega) (by omega), write_other _ (by omega) hi (by omega)]

private theorem written (m : State) (start : Nat) (xs : List UInt8)
    (fits : start + xs.length ≤ 65536) :
    bytesAt (putBytes m start xs) start xs := by
  induction xs generalizing m start with
  | nil => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | cons b bs ih =>
    simp only [List.length_cons] at fits
    change bytesAt (putBytes (m.write (.ofNat 64 start) b) (start + 1) bs) _ _
    intro i hi
    cases i with
    | zero =>
      rw [Nat.add_zero, disjoint _ _ _ (by omega) _ (by omega) (by omega)]
      simp [State.write, State.read]
    | succ i =>
      rw [show start + (i + 1) = start + 1 + i by omega]
      exact ih _ _ (by omega) i (Nat.lt_of_succ_lt_succ hi)

theorem input_bytes (line : List UInt8) (ok : LineOK line) (m : State) :
    bytesAt (AArch64.CPU.submit m line) 0 (line ++ [0]) := by
  have bound := ok.bound
  unfold capacity at bound
  exact written { m with pc := 0 } 0 _ (by simp; omega)

theorem submit_preserves (m : State) {line : List UInt8} (ok : LineOK line)
    (i : Nat) (outside : 256 ≤ i) (hi : i < 65536) :
    (AArch64.CPU.submit m line).read (.ofNat 64 i) = m.read (.ofNat 64 i) := by
  have bound := ok.bound
  unfold capacity at bound
  exact disjoint { m with pc := 0 } 0 (line ++ [0]) (by simp; omega) i hi (by simp; omega)

private theorem submit_get (m : State) (line : List UInt8) (r : Kraken.AArch64.XReg) :
    (AArch64.CPU.submit m line).get r = m.get r := by
  suffices ∀ xs : List (UInt8 × Nat), ∀ s : State,
      (xs.foldl (fun w (b, i) => w.write (.ofNat 64 i) b) s).get r = s.get r from
    this _ { m with pc := 0 }
  intro xs
  induction xs with
  | nil => intro; rfl
  | cons x _ ih => intro s; exact ih (s.write (.ofNat 64 x.2) x.1)

/-- The private token stream contains raw text outside numeric literals.
Use the published Kraken keyword table but define the storage layout here. -/
def keywordByte (k : Spec.Keyword) : UInt8 :=
  ((AArch64.Interpreter.keywords.find? (·.word == k.spelling)).map (·.token.toUInt8)).getD 0

theorem keywordByte_nonzero (k : Spec.Keyword) : keywordByte k ≠ 0 := by
  cases k <;> decide +kernel

def littleEndian (n width : Nat) : List UInt8 :=
  (List.range width).map (fun i => (n >>> (8 * i)).toUInt8)

def valueBytes : Spec.Value → List UInt8
  | .integer n => littleEndian n.toUInt16.toNat 2
  | .single n => littleEndian n.bits.toNat 4
  | .double n => littleEndian n.bits.toNat 8

def tokenBytes : Spec.Token → List UInt8
  | .keyword k => [keywordByte k]
  | .char c => [c.toNat.toUInt8]
  | .numeric v =>
    let marker : UInt8 := match v.kind with
      | .integer => 28
      | .single => 29
      | .double => 31
    marker :: valueBytes v
  | .hex => [12]
  | .octal => [11]

def record (line : Spec.Line) :=
  littleEndian line.number 2 ++ line.body.flatMap tokenBytes ++ [0]

theorem token_size (t : Spec.Token) : (tokenBytes t).length = t.size := by
  cases t with
  | numeric v => cases v <;> simp [tokenBytes, valueBytes, littleEndian, Spec.Token.size]
  | _ => rfl

theorem record_size (line : Spec.Line) :
    (record line).length = 3 + (line.body.map Spec.Token.size).sum := by
  simp [record, littleEndian, List.length_flatMap, token_size]
  change 2 + (line.body.map Spec.Token.size).sum + 1 = _
  omega

theorem program_size (lines : List Spec.Line) :
    (lines.flatMap record).length = Spec.used lines := by
  suffices ∀ n : Nat, n + (lines.flatMap record).length =
      lines.foldl (fun n line => n + 3 + (line.body.map Spec.Token.size).sum) n by
    simpa [Spec.used] using this 0
  induction lines with
  | nil => simp
  | cons l ls ih =>
    intro n
    rw [List.foldl_cons, ← ih, List.flatMap_cons, List.length_append, record_size]
    omega

def slot (letter : Fin 26) : Spec.NumericType → Nat
  | .integer => 512 + 2 * letter.val
  | .single => 564 + 4 * letter.val
  | .double => 668 + 8 * letter.val

/-- MBF admits many bit patterns for zero. readPacked ignores the
mantissa when the exponent is zero, and writePacked emits all zeroes.
This normalization concerns scalar memory only. Tokens retain their
original bytes for LIST and EDIT. -/
def storageValue : Spec.Value → Spec.Value
  | .integer n => .integer n
  | .single f => if f.bits.toNat / 2^24 = 0 then .single ⟨0⟩ else .single f
  | .double f => if f.bits.toNat / 2^56 = 0 then .double ⟨0⟩ else .double f

theorem storageValue_kind (v : Spec.Value) : (storageValue v).kind = v.kind := by
  cases v <;> simp only [storageValue] <;> first | rfl | split <;> rfl

def scalar (w : Spec.Workspace) (letter : Fin 26) (kind : Spec.NumericType) :=
  storageValue (w.vars.read ⟨Char.ofNat (65 + letter.val), kind⟩)

/-- At boot X11 is zero. The first dispatch initializes it to the base
of program storage. Later it points just past the last line. -/
structure Stored (w : Spec.Workspace) (m : State) : Prop where
  capacity : Spec.used w.lines ≤ 60300
  current : m.get .X9 = .ofNat 64 w.current
  limit : (w.lines = [] ∧ m.get .X11 = 0) ∨ m.get .X11 = .ofNat 64 (1024 + Spec.used w.lines)
  listing : bytesAt m 1024 (w.lines.flatMap record)
  typed : ∀ i k, (scalar w i k).kind = k
  values : ∀ i k, bytesAt m (slot i k) (valueBytes (scalar w i k))

theorem Stored.initial : Stored {} {} := by
  refine ⟨by decide, ?_, Or.inl ⟨rfl, ?_⟩, ?_, ?_, ?_⟩
  · simp [State.get]
  · simp [State.get]
  · simp [bytesAt]
  · intro i k; cases k <;> rfl
  · intro i k j hj
    cases k <;> simp [State.read, scalar, storageValue, Spec.Values.read, Spec.Value.zero, valueBytes,
      littleEndian, show (Int16.toUInt16 0).toNat = 0 by rfl]

private theorem preserve_bytes {line : List UInt8} (ok : LineOK line)
    {m start bs} (has : bytesAt m start bs)
    (lo : 256 ≤ start) (hi : start + bs.length ≤ 65536) :
    bytesAt (AArch64.CPU.submit m line) start bs := by
  intro i h
  rw [submit_preserves _ ok _ (by omega) (by omega)]
  exact has i h

theorem Stored.submit {w m line} (h : Stored w m) (ok : LineOK line) :
    Stored w (AArch64.CPU.submit m line) := by
  refine ⟨h.capacity, ?_, ?_, ?_, h.typed, ?_⟩
  · rw [submit_get]; exact h.current
  · rw [submit_get]; exact h.limit
  · apply preserve_bytes ok h.listing (by decide)
    rw [program_size]
    have := h.capacity
    omega
  · intro i k
    apply preserve_bytes ok (h.values i k)
    · cases k <;> simp [slot] <;> omega
    · have bound (v : Spec.Value) : (valueBytes v).length ≤ 8 := by
        cases v <;> simp [valueBytes, littleEndian]
      have := bound (scalar w i k)
      cases k <;> simp only [slot] <;> omega

/-- Relate a source prompt directly to the Kraken BASIC CPU. -/
def Prompt (w : Spec.Workspace) (t : Kraken.AArch64.MachineState) : Prop :=
  ∃ m, Stored w m ∧ AArch64.Workspace m t

theorem Prompt.initial : Prompt {} AArch64.Machine.initial :=
  ⟨_, Stored.initial, AArch64.Workspace.initial⟩

theorem small_mask {i : Nat} (h : i < 65536) :
    mask (.ofNat 64 i) = .ofNat 64 i := by
  rw [← BitVec.toNat_inj, mask, BitVec.toNat_and]
  change ((i % 2^64) &&& (2^16 - 1)) = i % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Submitting any editor line makes its bytes and final NUL visible
to the Kraken interpreter, with the old program and variables
intact. This covers the full input buffer as well as an empty line. -/
theorem Prompt.submit {w t line} (h : Prompt w t) (ok : LineOK line) :
    let sent := AArch64.Machine.submit t line
    Prompt w sent ∧ sent.pc = 0 ∧
      Mem.loadBytes sent.data.dmem 0 (line.length + 1) = some (line ++ [0]) := by
  obtain ⟨m, hw, rep⟩ := h
  have work := rep.submit line
  refine ⟨⟨_, hw.submit ok, work⟩, rfl, ?_⟩
  let sent := AArch64.Machine.submit t line
  have loaded : (List.range (line.length + 1)).map
      (fun i => sent.data.dmem.get? (0 + BitVec.ofNat 64 i)) = (line ++ [0]).map some := by
    apply List.ext_getElem
    · simp
    intro i _ hi
    rw [List.length_map] at hi
    have bound := ok.bound
    unfold capacity at bound
    have small : i < 65536 := by simp at hi; omega
    have fits : (BitVec.ofNat 64 i).toNat < 65536 := by rw [BitVec.toNat_ofNat]; omega
    have raw := work.machine.data.mem _ fits
    have value := input_bytes line ok m i hi
    rw [Nat.zero_add, State.read, small_mask small] at value
    rw [value] at raw
    simp only [List.getElem_map, List.getElem_range]
    unfold Mem.loadBytes at raw
    change Mem.loadBytes sent.data.dmem (.ofNat 64 i) 1 = _ at raw
    simp [Mem.loadBytes] at raw ⊢
    cases eq : sent.data.dmem[BitVec.ofNat 64 i]? <;> simp [eq] at raw ⊢
    exact raw
  rw [Mem.loadBytes, loaded, List.mapM_map]
  simpa only [List.map_id] using! List.mapM_pure (m := Option) (l := line ++ [0]) (f := id)

end GWBasic.Proofs.Interactive
