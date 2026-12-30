import GWBasic.Proofs.Text.Listing.Buffer
import GWBasic.Proofs.Text.Listing.Letters

/-! The space inserted by LIST after a keyword depends on the next
tag. A few reserved names may immediately precede &H or &O. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

open Core AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword)
open Flow (packed size head address size_cons head_cons)
open Text.Control (Tokens)
open Text.Record (unpack unpackToken)
open Store.Extended (CodeOK tag printable_byte)

variable {m t : CPU.State} {stop gas reserve : Nat} {xs ys : Code} {x : Token}

verify_text L.afterToken .. L.checkListRadix_20
verify_text L.listSpace .. L.listSpace_8

private def numbers : List Test.Case :=
  [⟨.eq, 28, textpc%L.listSpace⟩, ⟨.eq, 29, textpc%L.listSpace⟩, ⟨.eq, 31, textpc%L.listSpace⟩, ⟨.lt, 48, textpc%L.checkListLetter⟩, ⟨.lt, 58, textpc%L.listSpace⟩]

private theorem numbersCheck : Test.Chain .X1 textpc%L.checkListLetter textpc%L.afterToken_8 numbers := by
  scan_chain L.afterToken_8 to L.checkListLetter

private def letterTests : List Test.Case :=
  [⟨.ge, 128, textpc%L.listSpace⟩, ⟨.lt, 65, textpc%L.checkListRadix⟩, ⟨.lt, 91, textpc%L.listSpace⟩]

private theorem lettersCheck : Test.Chain .X1 textpc%L.checkListRadix textpc%L.checkListLetter letterTests := by
  scan_chain L.checkListLetter to L.checkListRadix

private def punctuation : List Test.Case :=
  [⟨.eq, 12, textpc%L.listSpace⟩, ⟨.eq, 11, textpc%L.listSpace⟩, ⟨.ne, 46, textpc%L.listBody⟩]

private theorem punctuationCheck : Test.Chain .X1 textpc%L.listSpace textpc%L.checkListRadix punctuation := by
  scan_chain L.checkListRadix to L.listSpace

private def decimal (b : UInt8) := b == 28 || b == 29 || b == 31 || (48 ≤ b.toNat && b.toNat < 58)
private def letter (b : UInt8) := 128 ≤ b.toNat || (65 ≤ b.toNat && b.toNat < 91)
private def pointOrRadix (b : UInt8) := b == 12 || b == 11 || b == 46
def separated (b : UInt8) := decimal b || letter b || pointOrRadix b

private theorem numberPC : ∀ b : UInt8, Test.select textpc%L.checkListLetter (CPU.widen b) numbers =
    if decimal b then textpc%L.listSpace else textpc%L.checkListLetter := by decide +kernel
private theorem letterPC : ∀ b : UInt8, Test.select textpc%L.checkListRadix (CPU.widen b) letterTests =
    if letter b then textpc%L.listSpace else textpc%L.checkListRadix := by decide +kernel
private theorem otherPC : ∀ b : UInt8, Test.select textpc%L.listSpace (CPU.widen b) punctuation =
    if pointOrRadix b then textpc%L.listSpace else textpc%L.listBody := by decide +kernel

theorem decideSpace {b : UInt8} (val : m.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+22) textpc%L.afterToken_8 m =
      segment g (if separated b then textpc%L.listSpace else textpc%L.listBody) t ∧ Frame m t [] := by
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

private theorem blank : Message textpc%L.listSpace textpc%L.listSpace_8 [32] :=
  .byte textstep%L.listSpace textstep%L.listSpace_4 (by decide +kernel) (by decide +kernel) (.done _)

def extra (b : UInt8) := if separated b then " " else ""

theorem afterName (buf : Buffer stop xs m)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+28) textpc%L.afterToken m =
      output (encoded (extra (head xs))) (segment g textpc%L.listBody t) ∧ Frame m t [.X0, .X1, .X27, .X30] := by
  have load : ∃ a : CPU.State, segment (gas+28) textpc%L.afterToken m = segment (gas+26) textpc%L.afterToken_8 a ∧
      Frame m a [.X27, .X1] ∧ a.get .X1 = CPU.widen (head xs) := by
    scan_segment L.afterToken .. L.afterToken_4
    refine ⟨_, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, read_put, pos, small_mask buf.fits, buf.read]
  obtain ⟨a, read, fr, val⟩ := load
  obtain ⟨g, t, lo, test, keep⟩ := decideSpace val (gas+4)
  rw [read, test, extra]
  have saved := fr.trans (keep.weaken (by decide))
  split
  · obtain ⟨k, rfl⟩ := splitGas g 4
    obtain ⟨e, mem, put⟩ := blank t (k+1)
    exact ⟨k, e, by omega, put.trans (by rw [more (textstep%L.listSpace_8 _)]; rfl),
      (saved.weaken (by decide)).trans (mem.weaken (by decide))⟩
  · exact ⟨g, t, by omega, rfl, saved.weaken (by decide)⟩


verify_text L.listName .. L.listName_24

def radix (b : UInt8) := b == 11 || b == 12

def suffix (name : String) (b : UInt8) :=
  if bare name && radix b then "" else extra b

private theorem next (buf : Buffer stop xs m)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+7) textpc%L.listName m =
        segment g (if radix (head xs) then textpc%L.listBody else textpc%L.afterToken) t ∧
      Frame m t [.X27,.X1] := by
  have load : ∃ t, segment (gas+7) textpc%L.listName m = segment (gas+5) textpc%L.listName_8 t ∧
      Frame m t [.X27, .X1] ∧ t.get .X1 = CPU.widen (head xs) := by
    scan_segment L.listName .. L.listName_4
    refine ⟨_,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put, read_put, pos, small_mask buf.fits, buf.read]
  obtain ⟨a,step,fr,val⟩ := load
  have first : (a.get .X1 == 11) = (head xs == 11) := by rw [val]; exact
    (by decide +kernel : ∀ b : UInt8, (CPU.widen b == 11) = (b == 11)) _
  have second : (a.get .X1 == 12) = (head xs == 12) := by rw [val]; exact
    (by decide +kernel : ∀ b : UInt8, (CPU.widen b == 12) = (b == 12)) _
  rw [step]
  scan_segment L.listName_8 .. L.listName_12
  rw [compared_eq, first, radix]
  cases h : head xs == 11 with
  | true => exact ⟨gas+3,_,by omega,rfl,fr.cmp⟩
  | false =>
    rw [ite_eq_right (by decide : ¬ false = true),Bool.false_or]
    scan_segment L.listName_16 .. L.listName_20
    rw [compared_eq,get_compared,second]
    split
    · exact ⟨gas+1,_,by omega,rfl,fr.cmp.cmp⟩
    · rw [internal (textstep%L.listName_24 _)]
      exact ⟨gas,_,by omega,rfl,fr.cmp.cmp⟩

theorem following (buf : Buffer stop xs m)
    (pos : m.get .X4 = .ofNat 64 (address stop xs)) (name : String) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+35) (finish name) m =
      output (encoded (suffix name (head xs))) (segment g textpc%L.listBody t) ∧
      Frame m t [.X0,.X1,.X27,.X30] := by
  rw [suffix,finish]
  cases test : bare name with
  | false =>
    obtain ⟨g,t,left,path,keep⟩ := afterName buf pos (gas+7)
    exact ⟨g,t,by omega,path,keep⟩
  | true =>
    obtain ⟨g,t,left,step,fr⟩ := next buf pos (gas+28)
    rw [Bool.true_and,ite_eq_left rfl,step]
    split
    · exact ⟨g,t,by omega,rfl,fr.weaken (by decide)⟩
    · obtain ⟨k,rfl⟩ := splitGas g 28
      obtain ⟨j,u,lo,path,keep⟩ := afterName (buf.keep fr.mem) ((fr.reg _ (by decide)).trans pos) k
      exact ⟨j,u,by omega,path,(fr.weaken (by decide)).trans keep⟩


end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
