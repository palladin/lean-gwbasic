import GWBasic.Proofs.Text.Files.Tail
import GWBasic.Proofs.Text.Files.Quotes

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

/-- The scan starts just past the opening quote. A missing closing
quote puts the end pointer on the terminating zero. -/
def nameBytes (xs : List UInt8) := xs.takeWhile (· != 34)
def tailBytes (xs : List UInt8) := xs.drop ((nameBytes xs).length + 1)

def named (verb : UInt8) (bytes : List UInt8) : Command :=
  if bytes.isEmpty then .badName
  else if verb = 1 then .load (spelling bytes) else .save (spelling bytes)

def quoted (verb : UInt8) (xs : List UInt8) : Command :=
  if validTail verb (tailBytes xs) then named verb (nameBytes xs) else .syntax

variable {xs : List UInt8}

private theorem scan (op : Valid verb) (lo : i ≤ capacity)
    (h : Input line j xs) (fuel : 9*xs.length+10 ≤ gas) :
    run line gas 4308 i j k verb b f =
      .ok (result line i (j+(nameBytes xs).length) verb (validTail verb (tailBytes xs))) := by
  induction xs generalizing j gas b f with
  | nil =>
    obtain ⟨g,rfl⟩ := spend (gas := gas) 2
    rw [nameRead h.ok h.fits,h.zero,endName,ite_eq_left rfl]
    exact answer op lo h.smaller (by omega)
  | cons x xs ih =>
    rw [List.length_cons] at fuel
    obtain ⟨g,rfl⟩ := spend (gas := gas) 4
    rw [nameRead h.ok h.fits,h.read,endName,ite_eq_right h.nonzero,closeQuote]
    by_cases q : x = 34
    · subst x
      obtain ⟨n,rfl⟩ := spend (gas := g) 1
      rw [ite_eq_left rfl,initTail]
      exact trailing (xs := xs) op lo h.smaller h.more (by omega)
    have name : nameBytes (x::xs) = x :: nameBytes xs := by simp [nameBytes, q]
    have tail : tailBytes (x::xs) = tailBytes xs := by
      rw [tailBytes,name,List.length_cons]
      rfl
    obtain ⟨n,rfl⟩ := spend (gas := g) 2
    rw [ite_eq_right q,nextByte,nextName,name,tail,List.length_cons,
      show j+((nameBytes xs).length+1) = j+1+(nameBytes xs).length by omega]
    exact ih h.more (by omega)

private theorem extract (h : Input line i xs) (verb : UInt8) :
    reply line i (i+(nameBytes xs).length) verb = named verb (nameBytes xs) := by
  have taken : xs.take (nameBytes xs).length = nameBytes xs := by
    have e : nameBytes xs ++ xs.dropWhile (· != 34) = xs := List.takeWhile_append_dropWhile
    conv => lhs; arg 2; rw [← e]
    exact List.take_left
  rw [reply,h.rest,Nat.add_sub_cancel_left,taken,named]
  cases nameBytes xs with
  | nil => simp
  | cons b bs => simp

theorem quote (op : Valid verb) (h : Input line (i+1) xs) (fuel : 9*xs.length+12 ≤ gas) :
    run line gas 4300 i j k verb b f = .ok (quoted verb xs) := by
  obtain ⟨n,rfl⟩ := spend (gas := gas) 2
  rw [enterQuote,initName,scan op h.smaller h (by omega),result,extract h]
  rfl

def operand (verb : UInt8) (xs : List UInt8) : Command :=
  match skip xs with
  | [] => .missing
  | x :: ys => if x = 34 then quoted verb ys else .syntax

theorem argument (op : Valid verb) (h : Input line (i+1) xs) (fuel : 9*xs.length+12 ≤ gas) :
    run line gas 4256 i j k verb b f = .ok (operand verb xs) := by
  induction xs generalizing i gas b f with
  | nil =>
    obtain ⟨n,rfl⟩ := spend (gas := gas) 5
    rw [skipBlank,blankRead h.ok h.fits,Nat.add_zero,h.zero,moreBlanks,
      ite_eq_right (by decide : (0 : UInt8) ≠ 32),missing,ite_eq_left rfl]
    exact needName (by omega)
  | cons x xs ih =>
    rw [List.length_cons] at fuel
    obtain ⟨n,rfl⟩ := spend (gas := gas) 4
    rw [skipBlank,blankRead h.ok h.fits,Nat.add_zero,h.read,moreBlanks]
    by_cases blank : x = 32
    · subst x
      rw [ite_eq_left rfl,operand,skip_blank]
      exact ih h.more (by omega)
    obtain ⟨g,rfl⟩ := spend (gas := n) 3
    rw [ite_eq_right blank,missing,ite_eq_right h.nonzero,expectQuote,operand,keep_first blank]
    by_cases q : x = 34
    · obtain ⟨n,rfl⟩ := spend (gas := g) 1
      simp only [q,↓reduceIte]
      rw [atQuote]
      exact quote op h.more (by omega)
    simp only [ite_eq_right q]
    exact badOption (by omega)

def suffix (verb : UInt8) : List UInt8 → Command
  | [] => .missing
  | x :: xs =>
    if x = 32 then operand verb xs else if x = 34 then quoted verb xs else .ordinary

theorem boundary (op : Valid verb) (h : Input line i xs) (fuel : 9*xs.length+15 ≤ gas) :
    run line gas 4244 i j k verb b f = .ok (suffix verb xs) := by
  obtain ⟨n,rfl⟩ := spend (gas := gas) 3
  rw [boundaryRead h.ok h.fits,Nat.add_zero i,boundarySpace]
  cases xs with
  | nil =>
    obtain ⟨g,rfl⟩ := spend (gas := n) 1
    rw [h.zero,ite_eq_right (by decide : (0 : UInt8) ≠ 32),endVerb,ite_eq_left rfl]
    exact needName (by omega)
  | cons x xs =>
    rw [List.length_cons] at fuel
    rw [h.read,suffix]
    by_cases blank : x = 32
    · rw [ite_eq_left blank,ite_eq_left blank]
      exact argument op h.more (by omega)
    obtain ⟨g,rfl⟩ := spend (gas := n) 3
    rw [ite_eq_right blank,endVerb,ite_eq_right h.nonzero,prefixQuote,ite_eq_right blank]
    by_cases q : x = 34
    · rw [ite_eq_left q,ite_eq_left q]
      exact quote op h.more (by omega)
    rw [ite_eq_right q,ite_eq_right q]
    exact ordinary (by omega)

end GWBasic.Proofs.Text.Files.Parser
