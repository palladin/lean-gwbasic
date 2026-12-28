import GWBasic.Proofs.Interactive.Control.Cursor

/-! The tests on X1 distinguish punctuation, numeric tags and keywords.
A character is decoded only at a token boundary. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token spaces)
open Store (CodeOK tag tag_ok Printable)

theorem high_keyword (k : Spec.Keyword) : 128 ≤ (keywordByte k).toNat := by
  cases k <;> decide +kernel

variable {xs : Code} {x : Token} {b : UInt8} {c : Char}
  {m : CPU.State} {stop : Nat}

theorem tag_char (ok : CodeOK (x :: xs)) (lo : 32 ≤ b.toNat) (hi : b.toNat ≤ 126) :
    tag x = b ↔ x = .char (Char.ofNat b.toNat) := by
  cases x with
  | char c =>
    change c.toNat.toUInt8 = b ↔ _
    have eq := Store.printable_byte (ok c (by simp))
    constructor
    · intro h
      rw [← h, eq, Char.ofNat_toNat]
    · rintro ⟨⟩
      rw [Reader.char_code]; simp
  | keyword k =>
    have := high_keyword k
    change keywordByte k = b ↔ _
    constructor
    · intro eq; rw [eq] at this; omega
    · simp
  | numeric v =>
    cases v <;> simp only [tag, tokenBytes, Spec.Value.kind, List.headD_cons, reduceCtorEq,
      iff_false] <;> intro eq <;> subst b <;> contradiction
  | octal | hex =>
    simp only [tag, tokenBytes, List.headD_cons, reduceCtorEq, iff_false]
    intro eq; subst b; contradiction

theorem head_char (ok : CodeOK xs) (lo : 32 ≤ b.toNat) (hi : b.toNat ≤ 126) :
    head xs = b ↔ ∃ tail, xs = .char (Char.ofNat b.toNat) :: tail := by
  cases xs with
  | nil =>
    change (0 : UInt8) = b ↔ _
    constructor
    · intro eq; subst b; contradiction
    · simp
  | cons x xs =>
    rw [head_cons, tag_char ok lo hi]
    simp

theorem head_space (ok : CodeOK xs) :
    head xs = 32 ↔ ∃ tail, xs = .char ' ' :: tail :=
  head_char (b := 32) ok (by decide) (by decide)

theorem head_colon (ok : CodeOK xs) :
    head xs = 58 ↔ ∃ tail, xs = .char ':' :: tail :=
  head_char (b := 58) ok (by decide) (by decide)

theorem head_quote (ok : CodeOK xs) :
    head xs = 39 ↔ ∃ tail, xs = .char '\'' :: tail :=
  head_char (b := 39) ok (by decide) (by decide)

theorem head_digit (ok : CodeOK xs) (h : Reader.digit (head xs)) :
    ∃ tail, xs = .char (Char.ofNat (head xs).toNat) :: tail := by
  unfold Reader.digit at h
  exact (head_char (b := head xs) ok (by omega) (by omega)).mp rfl

theorem space_free (xs : Code) : ∀ tail, spaces xs ≠ .char ' ' :: tail := by
  induction xs with
  | nil => simp [spaces]
  | cons x xs ih =>
    rw [spaces, List.dropWhile_cons]
    split
    · exact ih
    · rename_i h
      simp_all

theorem space_skip (xs : Code) : Spec.Parser.skipSeparators (spaces xs) =
    Spec.Parser.skipSeparators xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = .char ' '
    · subst x; simpa [spaces, Spec.Parser.skipSeparators] using ih
    · rw [spaces, List.dropWhile_cons, ite_eq_right (by simpa using h)]

theorem spaces_eq (h : head xs ≠ 32) : spaces xs = xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [spaces, List.dropWhile_cons]
    split
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      exact False.elim (h rfl)
    · rfl

theorem Cursor.tests {pc next : Int64} {cases : List Test.Case} (h : Cursor stop xs m)
    (chain : Test.Chain .X1 next pc cases) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+cases.length*2) pc m =
      exec g (Test.select next (CPU.widen (head xs)) cases) t ∧
      Frame m t [] ∧ Cursor stop xs t := by
  obtain ⟨g, t, lo, fr, run⟩ := chain.run m gas
  rw [h.val] at run
  exact ⟨g, t, lo, run, fr, h.keep fr⟩

abbrev scanRegs : List XReg := [.X27, .X1, .X4]

structure DropOne (pc dst : Int64) : Prop where
  step : ∀ gas s, exec (gas+1) pc s = exec gas (pc+4) (s.put .X4 (s.get .X4+1))
  spaces : Spaces (pc+4) dst

theorem DropOne.run {pc dst} (loop : DropOne pc dst) (h : Cursor stop (x :: xs) m)
    (one : (tokenBytes x).length = 1) (gas : Nat) :
    ∃ t, exec (gas+4+leading (packed xs)*6+1) pc m = exec gas dst t ∧
      Frame m t scanRegs ∧ Cursor stop (Spec.spaces xs) t := by
  let a := m.put .X4 (m.get .X4+1)
  have fr : Frame m a scanRegs := Frame.refl.put (by decide)
  have pos : a.get .X4 = .ofNat 64 (address stop xs) := by
    unfold a
    rw [get_put, ite_eq_left rfl, h.toBuffer.nextPtr h.ptr one]
  obtain ⟨t, run, keep, cur⟩ := Cursor.skip loop.spaces gas
    (h.toBuffer.tail.keep fr.mem) pos
  exact ⟨t, (loop.step _ _).trans run, fr.trans keep, cur⟩

open Lean in
macro "drop_one " lo:num " to " hi:num : tactic => do
  let addr := lo.getNat
  let step := mkIdent s!"at{addr}".toName
  let first := Syntax.mkNumLit (toString (addr+4))
  let a := mkIdent s!"at{addr+4}".toName
  let b := mkIdent s!"at{addr+8}".toName
  let c := mkIdent s!"at{addr+12}".toName
  let d := mkIdent s!"at{addr+16}".toName
  let e := mkIdent s!"at{addr+20}".toName
  let f := mkIdent s!"at{addr+24}".toName
  `(tactic| (
    refine ⟨fun _ s => more ($step s), ?_⟩
    change Spaces $first $hi
    space_loop $a $b $c $d $e $f))

macro "drop_one " lo:ident " to " hi:ident : tactic => do
  `(tactic| drop_one $(← Site.number lo):num to $(← Site.number hi):num)

end GWBasic.Proofs.Interactive.Entry.Flow
