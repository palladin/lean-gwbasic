import GWBasic.Proofs.Text.Files.Answer
import GWBasic.Proofs.Text.Files.Option

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

def skip (xs : List UInt8) := xs.dropWhile (· == 32)

def ascii (xs : List UInt8) : Bool :=
  match skip xs with
  | [] => false
  | a :: ys => lower a == 97 && (skip ys).isEmpty

def validTail (verb : UInt8) (xs : List UInt8) : Bool :=
  match skip xs with
  | [] => true
  | a :: ys => verb == 2 && a == 44 && ascii ys

def result (line : List UInt8) (i j : Nat) (verb : UInt8) (valid : Bool) : Command :=
  if valid then reply line i j verb else .syntax

theorem skip_blank (xs) : skip (32::xs) = skip xs := by rw [skip,List.dropWhile_cons]; rfl

theorem keep_first {x : UInt8} (h : x ≠ 32) (xs) : skip (x::xs) = x::xs := by
  simp [skip,h]

variable {xs : List UInt8}

/-- A successful ASCII option must end in blanks or the terminator. -/
theorem endOption (op : Valid verb) (lo : i ≤ capacity) (hi : j ≤ capacity)
    (h : Input line (k+1) xs) (fuel : 9*xs.length+11 ≤ gas) :
    run line gas 4400 i j k verb b f =
      .ok (result line i j verb (skip xs).isEmpty) := by
  induction xs generalizing k gas b f with
  | nil =>
    obtain ⟨g,rfl⟩ := spend (gas := gas) 5
    rw [afterOption h.ok h.fits, h.zero, lastBlank, ite_eq_right (by decide : (0 : UInt8) ≠ 32),
      lastEnd, ite_eq_left rfl]
    exact answer op lo hi (by omega)
  | cons x xs ih =>
    rw [List.length_cons] at fuel
    obtain ⟨g,rfl⟩ := spend (gas := gas) 4
    rw [afterOption h.ok h.fits, h.read, lastBlank]
    by_cases blank : x = 32
    · subst x
      rw [ite_eq_left rfl, skip_blank]
      exact ih h.more (by omega)
    rw [ite_eq_right blank,keep_first blank]
    obtain ⟨n,rfl⟩ := spend (gas := g) 1
    rw [lastEnd,ite_eq_right h.nonzero]
    exact badOption (by omega)

/-- Read A or a after a comma. All other options are syntax errors. -/
theorem option (op : Valid verb) (lo : i ≤ capacity) (hi : j ≤ capacity)
    (h : Input line (k+1) xs) (fuel : 9*xs.length+10 ≤ gas) :
    run line gas 4372 i j k verb b f =
      .ok (result line i j verb (ascii xs)) := by
  induction xs generalizing k gas b f with
  | nil =>
    obtain ⟨g,rfl⟩ := spend (gas := gas) 7
    rw [afterComma h.ok h.fits,h.zero,optionBlank,ite_eq_right (by decide : (0 : UInt8) ≠ 32),
      foldOption,optionA,ite_eq_right (by decide : lower 0 ≠ 97)]
    exact badOption (by omega)
  | cons x xs ih =>
    rw [List.length_cons] at fuel
    obtain ⟨g,rfl⟩ := spend (gas := gas) 4
    rw [afterComma h.ok h.fits,h.read,optionBlank]
    by_cases blank : x = 32
    · subst x
      rw [ite_eq_left rfl,ascii,skip_blank]
      exact ih h.more (by omega)
    rw [ite_eq_right blank,ascii,keep_first blank]
    obtain ⟨n,rfl⟩ := spend (gas := g) 3
    rw [foldOption,optionA]
    by_cases a : lower x = 97
    · simp only [a,↓reduceIte,BEq.rfl,Bool.true_and]
      exact endOption op lo hi h.more (by omega)
    simp only [ite_eq_right a,beq_eq_false_iff_ne.mpr a,Bool.false_and]
    exact badOption (by omega)

/-- A quote can end either command. Only SAVE can have an option. -/
theorem trailing (op : Valid verb) (lo : i ≤ capacity) (hi : j ≤ capacity)
    (h : Input line (k+1) xs) (fuel : 9*xs.length+11 ≤ gas) :
    run line gas 4336 i j k verb b f =
      .ok (result line i j verb (validTail verb xs)) := by
  induction xs generalizing k gas b f with
  | nil =>
    obtain ⟨g,rfl⟩ := spend (gas := gas) 5
    rw [afterName h.ok h.fits,h.zero,tailBlank,ite_eq_right (by decide : (0 : UInt8) ≠ 32),
      tailEnd,ite_eq_left rfl]
    exact answer op lo hi (by omega)
  | cons x xs ih =>
    rw [List.length_cons] at fuel
    obtain ⟨g,rfl⟩ := spend (gas := gas) 4
    rw [afterName h.ok h.fits,h.read,tailBlank]
    by_cases blank : x = 32
    · subst x
      rw [ite_eq_left rfl, validTail, skip_blank]
      exact ih h.more (by omega)
    rw [ite_eq_right blank,validTail,keep_first blank]
    obtain ⟨n,rfl⟩ := spend (gas := g) 3
    rw [tailEnd,ite_eq_right h.nonzero,isSave]
    by_cases save : verb = 2
    · simp only [save,↓reduceIte,BEq.rfl,Bool.true_and]
      obtain ⟨a,rfl⟩ := spend (gas := n) 2
      rw [comma]
      by_cases good : x = 44
      · simp only [good,↓reduceIte,BEq.rfl,Bool.true_and]
        exact option (Or.inr rfl) lo hi h.more (by omega)
      simp only [ite_eq_right good,beq_eq_false_iff_ne.mpr good,Bool.false_and]
      exact badOption (by omega)
    simp only [ite_eq_right save,beq_eq_false_iff_ne.mpr save,Bool.false_and]
    exact badOption (by omega)

end GWBasic.Proofs.Text.Files.Parser
