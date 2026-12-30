import GWBasic.Proofs.Text.Files.Name
import GWBasic.Proofs.Text.Files.Verbs

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

/-- Folding the zero terminator never produces a letter. -/
def letter (xs : List UInt8) (n : Nat) := lower (xs[n]?.getD 0)

def loadWord (xs : List UInt8) : Bool :=
  letter xs 0 == 108 && letter xs 1 == 111 && letter xs 2 == 97 && letter xs 3 == 100

def saveWord (xs : List UInt8) : Bool :=
  letter xs 0 == 115 && letter xs 1 == 97 && letter xs 2 == 118 && letter xs 3 == 101

def keyword (xs : List UInt8) : Command :=
  if loadWord xs then suffix 1 (xs.drop 4)
  else if saveWord xs then suffix 2 (xs.drop 4)
  else .ordinary

variable {xs : List UInt8}

theorem Input.offset (h : Input line i xs) (n : Nat) :
    lower (line[i+n]?.getD 0) = letter xs n := by
  rw [← List.getElem?_drop,h.rest]
  rfl

theorem Input.advance (h : Input line i xs) {n : Nat} {c : UInt8}
    (seen : letter xs n = c) (letterOnly : lower 0 ≠ c) :
    Input line (i+(n+1)) (xs.drop (n+1)) := by
  refine ⟨h.ok, ?_, ?_⟩
  · rw [← h.offset] at seen
    by_cases beyond : line.length ≤ i+n
    · rw [List.getElem?_eq_none beyond] at seen
      exact False.elim (letterOnly seen)
    omega
  · rw [← List.drop_drop,h.rest]

private theorem last (h : Input line i xs) (op : Valid verb)
    {x : UInt8} (final : x = 100 ∨ x = 101) (fits : i + 3 ≤ line.length)
    (fuel : 9*xs.length+20 ≤ gas) :
    run line gas 4224 i j x.toNat verb b f =
      .ok (if letter xs 3 = x then suffix verb (xs.drop 4) else .ordinary) := by
  obtain ⟨g,rfl⟩ := spend (gas := gas) 4
  rw [fourth h.ok fits,foldFourth,h.offset,matchLast final]
  by_cases seen : letter xs 3 = x
  · rw [ite_eq_left seen,ite_eq_left seen]
    obtain ⟨n,rfl⟩ := spend (gas := g) 1
    rw [pastVerb]
    exact boundary op (h.advance seen (by rcases final with rfl | rfl <;> decide))
      (by rw [List.length_drop]; omega)
  rw [ite_eq_right seen,ite_eq_right seen]
  exact ordinary (by omega)

private theorem load (h : Input line i xs) (l : letter xs 0 = 108)
    (fuel : 9*xs.length+30 ≤ gas) :
    run line gas 4184 i j k verb b f = .ok (keyword xs) := by
  have one := h.advance l (by decide)
  obtain ⟨g,rfl⟩ := spend (gas := gas) 4
  rw [loadO h.ok one.fits,foldO,h.offset,isO]
  simp only [keyword,loadWord,saveWord,l,BEq.rfl,Bool.true_and,
    beq_eq_false_iff_ne.mpr (by decide : (108 : UInt8) ≠ 115),Bool.false_and,Bool.false_eq_true,↓reduceIte]
  by_cases o : letter xs 1 = 111
  · have two := h.advance o (by decide)
    obtain ⟨n,rfl⟩ := spend (gas := g) 4
    rw [ite_eq_left o,loadA h.ok two.fits,foldSecondA,h.offset,isSecondA]
    simp only [o,BEq.rfl,Bool.true_and]
    by_cases a : letter xs 2 = 97
    · have three := h.advance a (by decide)
      obtain ⟨g,rfl⟩ := spend (gas := n) 2
      rw [ite_eq_left a,markLoad,expectD]
      simp only [a,BEq.rfl,Bool.true_and,beq_iff_eq]
      exact last h (Or.inl rfl) (x := 100) (Or.inl rfl) three.fits (by omega)
    simp only [ite_eq_right a,beq_eq_false_iff_ne.mpr a,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    exact ordinary (by omega)
  simp only [ite_eq_right o,beq_eq_false_iff_ne.mpr o,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  exact ordinary (by omega)

private theorem save (h : Input line i xs) (s : letter xs 0 = 115)
    (fuel : 9*xs.length+31 ≤ gas) :
    run line gas 4140 i j k verb b f = .ok (keyword xs) := by
  have one := h.advance s (by decide)
  obtain ⟨g,rfl⟩ := spend (gas := gas) 4
  rw [saveA h.ok one.fits,foldA,h.offset,isA]
  simp only [keyword,loadWord,saveWord,s,BEq.rfl,Bool.true_and,
    beq_eq_false_iff_ne.mpr (by decide : (115 : UInt8) ≠ 108),Bool.false_and,Bool.false_eq_true,↓reduceIte]
  by_cases a : letter xs 1 = 97
  · have two := h.advance a (by decide)
    obtain ⟨n,rfl⟩ := spend (gas := g) 4
    rw [ite_eq_left a,saveV h.ok two.fits,foldV,h.offset,isV]
    simp only [a,BEq.rfl,Bool.true_and]
    by_cases v : letter xs 2 = 118
    · have three := h.advance v (by decide)
      obtain ⟨g,rfl⟩ := spend (gas := n) 3
      rw [ite_eq_left v,markSave,expectE,lastLetter]
      simp only [v,BEq.rfl,Bool.true_and,beq_iff_eq]
      exact last h (Or.inr rfl) (x := 101) (Or.inr rfl) three.fits (by omega)
    simp only [ite_eq_right v,beq_eq_false_iff_ne.mpr v,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    exact ordinary (by omega)
  simp only [ite_eq_right a,beq_eq_false_iff_ne.mpr a,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  exact ordinary (by omega)

private theorem start (h : Input line i xs) (fuel : 9*xs.length+36 ≤ gas) :
    run line gas 4120 i j k verb (line[i]?.getD 0) f = .ok (keyword xs) := by
  obtain ⟨g,rfl⟩ := spend (gas := gas) 3
  have head : lower (line[i]?.getD 0) = letter xs 0 := h.offset 0
  rw [fold_first,head,isL]
  by_cases l : letter xs 0 = 108
  · rw [ite_eq_left l]
    exact load h l (by omega)
  obtain ⟨n,rfl⟩ := spend (gas := g) 2
  rw [ite_eq_right l,isS]
  by_cases s : letter xs 0 = 115
  · rw [ite_eq_left s]
    exact save h s (by omega)
  simp only [ite_eq_right s,keyword,loadWord,saveWord,beq_eq_false_iff_ne.mpr l,
    beq_eq_false_iff_ne.mpr s,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  exact ordinary (by omega)

private theorem leading (h : Input line i xs) (fuel : 9*xs.length+39 ≤ gas) :
    run line gas 4100 i j k verb b f = .ok (keyword (skip xs)) := by
  induction xs generalizing i gas b f with
  | nil =>
    obtain ⟨n,rfl⟩ := spend (gas := gas) 3
    have ne : line[i]?.getD 0 ≠ 32 := by rw [h.zero]; decide
    rw [leading_read h.ok h.fits,leading_test,ite_eq_right ne]
    exact start (xs := []) h (by omega)
  | cons x xs ih =>
    rw [List.length_cons] at fuel
    obtain ⟨n,rfl⟩ := spend (gas := gas) 3
    rw [leading_read h.ok h.fits,leading_test]
    by_cases blank : x = 32
    · subst x
      obtain ⟨g,rfl⟩ := spend (gas := n) 2
      rw [h.read,ite_eq_left rfl,leading_next,skip_leading,skip_blank]
      exact ih h.more (by omega)
    have ne : line[i]?.getD 0 ≠ 32 := by rw [h.read]; exact blank
    rw [ite_eq_right ne,keep_first blank]
    exact start h (by rw [List.length_cons];omega)

theorem read (ok : LineOK line) :
    AArch64.ProgramFile.parse line = .ok (keyword (skip line)) := by
  rw [first,entry]
  exact leading ⟨ok,Nat.zero_le _,rfl⟩ (by omega)

end GWBasic.Proofs.Text.Files.Parser
