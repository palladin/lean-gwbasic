import GWBasic.Proofs.Interactive.Listing.Keyword

/-! LIST inserts one space after a keyword when concatenation would
join adjacent words. A plain source letter here is already uppercase. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)
open Spec (Keyword Token)
open Display (Printable)
open Store (tag CodeOK)

namespace Listing

verify_pc L.afterToken .. L.checkListRadix_20
verify_pc L.listSpace_8

private def numbers : List Test.Case :=
  [⟨.eq, 28, pc%L.listSpace⟩, ⟨.eq, 29, pc%L.listSpace⟩, ⟨.eq, 31, pc%L.listSpace⟩, ⟨.lt, 48, pc%L.checkListLetter⟩, ⟨.lt, 58, pc%L.listSpace⟩]

private theorem numbersCheck : Test.Chain .X1 pc%L.checkListLetter pc%L.afterToken_8 numbers := by
  test_chain L.afterToken_8 to L.checkListLetter

private def letters : List Test.Case :=
  [⟨.ge, 128, pc%L.listSpace⟩, ⟨.lt, 65, pc%L.checkListRadix⟩, ⟨.lt, 91, pc%L.listSpace⟩]

private theorem lettersCheck : Test.Chain .X1 pc%L.checkListRadix pc%L.checkListLetter letters := by
  test_chain L.checkListLetter to L.checkListRadix

private def punctuation : List Test.Case :=
  [⟨.eq, 12, pc%L.listSpace⟩, ⟨.eq, 11, pc%L.listSpace⟩, ⟨.ne, 46, pc%L.listBody⟩]

private theorem punctuationCheck : Test.Chain .X1 pc%L.listSpace pc%L.checkListRadix punctuation := by
  test_chain L.checkListRadix to L.listSpace

private def decimal (b : UInt8) := b == 28 || b == 29 || b == 31 || (48 ≤ b.toNat && b.toNat < 58)
private def letter (b : UInt8) := 128 ≤ b.toNat || (65 ≤ b.toNat && b.toNat < 91)
private def pointOrRadix (b : UInt8) := b == 12 || b == 11 || b == 46
def separated (b : UInt8) := decimal b || letter b || pointOrRadix b

private theorem numberPC : ∀ b : UInt8, Test.select pc%L.checkListLetter (CPU.widen b) numbers =
    if decimal b then pc%L.listSpace else pc%L.checkListLetter := by decide +kernel
private theorem letterPC : ∀ b : UInt8, Test.select pc%L.checkListRadix (CPU.widen b) letters =
    if letter b then pc%L.listSpace else pc%L.checkListRadix := by decide +kernel
private theorem otherPC : ∀ b : UInt8, Test.select pc%L.listSpace (CPU.widen b) punctuation =
    if pointOrRadix b then pc%L.listSpace else pc%L.listBody := by decide +kernel

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

theorem separation (ok : CodeOK xs) (upper : Lexical.notLower xs) :
    separated (head xs) = xs.head?.any Spec.needsSpace := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [head_cons]
    change separated (tag x) = Spec.needsSpace x
    cases x with
    | keyword k => cases k <;> decide +kernel
    | numeric v => cases v <;> rfl
    | hex | octal => rfl
    | char c =>
      have test : ∀ b : UInt8, 32 ≤ b.toNat → b.toNat ≤ 126 → (Char.ofNat b.toNat).isLower = false →
          separated b = Spec.wordChar (Char.ofNat b.toNat) := by decide +kernel
      have char := ok c (by simp)
      specialize test c.toNat.toUInt8
      rw [Store.printable_byte char, Char.ofNat_toNat] at test
      exact test char.1 char.2 upper

theorem decideSpace {b : UInt8} (val : m.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+22) pc%L.afterToken_8 m =
      segment g (if separated b then pc%L.listSpace else pc%L.listBody) t ∧ Frame m t [] := by
  obtain ⟨g, a, lo, fr, test⟩ := numbersCheck.runSegment m (gas+12)
  rw [val, numberPC] at test
  unfold separated
  by_cases d : decimal b
  · rw [ite_eq_left d] at test
    exact ⟨g, a, by omega, by simp [d]; exact test, fr⟩
  rw [ite_eq_right d] at test
  obtain ⟨k, rfl⟩ := splitGas g 6
  obtain ⟨u, t, left, keep, alpha⟩ := lettersCheck.runSegment a k
  rw [fr.reg _ (by decide), val, letterPC] at alpha
  by_cases l : letter b
  · rw [ite_eq_left l] at alpha
    simp only [l, Bool.or_true, Bool.true_or, ite_true]
    exact ⟨u, t, by omega, test.trans alpha, fr.trans keep⟩
  rw [ite_eq_right l] at alpha
  obtain ⟨j, rfl⟩ := splitGas u 6
  obtain ⟨v, e, spare, saved, rest⟩ := punctuationCheck.runSegment t j
  rw [keep.reg _ (by decide), fr.reg _ (by decide), val, otherPC] at rest
  simp only [Bool.eq_false_iff.mpr d, Bool.eq_false_iff.mpr l, Bool.false_or]
  exact ⟨v, e, by omega, test.trans (alpha.trans rest), (fr.trans keep).trans saved⟩

private theorem blank : Message pc%L.listSpace pc%L.listSpace_8 [32] := by emit_bytes

def extra (xs : Code) := if xs.head?.any Spec.needsSpace then " " else ""

theorem afterName (buf : Buffer stop xs m) (upper : Lexical.notLower xs)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+28) pc%L.afterToken m =
      Trace.emit (encoded (extra xs)) (segment g pc%L.listBody t) ∧ Frame m t [.X0, .X1, .X27, .X30] := by
  have load : ∃ a : CPU.State, segment (gas+28) pc%L.afterToken m = segment (gas+26) pc%L.afterToken_8 a ∧
      Frame m a [.X27, .X1] ∧ a.get .X1 = CPU.widen (head xs) := by
    segment_pc L.afterToken .. L.afterToken_4
    refine ⟨_, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, read_put, pos, small_mask buf.fits, buf.read]
  obtain ⟨a, read, fr, val⟩ := load
  obtain ⟨g, t, lo, test, keep⟩ := decideSpace val (gas+4)
  rw [separation buf.ok upper] at test
  rw [read, test, extra]
  have saved := fr.trans (keep.weaken (by decide))
  split
  · obtain ⟨k, rfl⟩ := splitGas g 4
    obtain ⟨e, mem, put⟩ := blank.segment t (k+1)
    exact ⟨k, e, by omega, put.trans (by rw [internal (step%L.listSpace_8 _)]; rfl),
      (saved.weaken (by decide)).trans (mem.weaken (by decide))⟩
  · exact ⟨g, t, by omega, rfl, saved.weaken (by decide)⟩

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
