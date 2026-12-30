import GWBasic.Proofs.Text.Expression.Symbols.Name
import GWBasic.Proofs.Interactive.Assignment.Memory

/-! An encoded text keyword cannot be a one-letter numeric variable. Expanding it might make variable? read a letter, but another name character would still precede any separator. -/

namespace GWBasic.Proofs.Text.Scalar

open Core AArch64 Interactive
open Control (Active Live Tokens Tail SourceAt)
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas leading)
open Interactive.Entry.Flow (packed head size splitArgs space_free)
open Interactive.Entry.Flow.Assignment (name)
open Kraken.AArch64 (MachineState XReg)
open Spec (Code Token spaces NumericType)
open Statement (Fragment Cursor)
open Expression (Input args rest Consumed)
open Defaults (alpha letter)
open Screen (Edge)
variable {xs ys zs : Code} {r : Fragment} {i : Fin 26} {kind : NumericType} {b : UInt8}

open Spec (wordChar identifier textKeywords variable?)

private theorem second {c : Char} (alpha : c.isAlpha)
    (reserved : textKeywords.contains (identifier (.char c :: xs)).1) :
    ∃ d ds, xs = .char d :: ds ∧ wordChar d := by
  have long : ∀ s ∈ textKeywords, 1 < s.length := by decide +kernel
  have len := long _ (List.contains_iff_mem.mp reserved)
  have short : (Spec.expand [.char c]).length = 1 := by simp [Spec.expand]
  have first : wordChar c = true := by simp [wordChar,alpha]
  cases xs with
  | nil => simp [identifier,first,short] at len
  | cons t ts =>
    cases t with
    | char d =>
      by_cases good : wordChar d
      · exact ⟨_,_,rfl,good⟩
      simp [identifier,first,good,short] at len
    | _ => simp [identifier,first,short] at len

theorem leftover {v : Spec.Variable} (invalid : Spec.Session.typeLetter xs = none)
    (read : variable? xs = some (v,ys)) : ∃ c cs, ys = .char c :: cs ∧ wordChar c := by
  cases xs with
  | nil => contradiction
  | cons t xs =>
    cases t with
    | char c =>
      rw [variable?] at read
      split at read
      · rename_i alpha
        have used : textKeywords.contains (identifier (.char c :: xs)).1 := by
          apply Classical.byContradiction
          intro no
          rw [Spec.Session.typeLetter] at invalid
          simp only [alpha,Bool.eq_false_iff.mpr no] at invalid
          contradiction
        obtain ⟨d,ds,rfl,w⟩ := second alpha used
        have ne : d ≠ '%' ∧ d ≠ '!' ∧ d ≠ '#' ∧ d ≠ ' ' := by
          refine ⟨?_,?_,?_,?_⟩ <;> intro eq <;> subst d <;> contradiction
        simp [Spec.Parser.variableName,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2,spaces] at read
        exact ⟨_,_,read.2.symm,w⟩
      · contradiction
    | _ => contradiction

theorem invalid (input : Input r xs) (bad : ¬ alpha (head xs)) {v : Spec.Variable}
    (read : variable? (args xs) = some (v,ys)) :
    ys ≠ [] ∧ ∀ c ∈ [',','='], ∀ tail, ys ≠ .char c :: tail := by
  obtain ⟨d,ds,rfl,w⟩ := leftover (Defaults.badLetter input.toTail input.aligned bad) read
  refine ⟨by simp,?_⟩
  intro c mem tail eq
  have same := Token.char.inj (List.cons.inj eq).1
  subst d
  simp at mem
  rcases mem with rfl | rfl <;> contradiction

end GWBasic.Proofs.Text.Scalar
