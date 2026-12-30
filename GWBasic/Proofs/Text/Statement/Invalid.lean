import GWBasic.Proofs.Text.Statement.Chain
import GWBasic.Proofs.Text.Statement.Exit

/-! A malformed direct assignment fails before expression evaluation.
This accounts both for a nonletter and for an expression keyword
used as a variable name. -/

namespace GWBasic.Proofs.Text.Statement

open Interactive
open Spec (Code Token identifier)
open Spec.Parser (skipSeparators splitStatement)

variable {w : Spec.Workspace} {env : Runtime} {packed : Spec.Workspace}
variable {c : Char} {xs ys : Code}

def commandNames := ["KEY","COLOR","LOCATE","SCREEN","WIDTH","DIM","DEF","DEFDBL","POKE","LINE","CHAIN"]

def invalid (xs : Code) : Prop :=
  (identifier xs).1 ∉ commandNames ∧
  Spec.symbol xs = throw (.basic .syntaxError)

theorem reserved_invalid {name : String} (alpha : c.isAlpha)
    (id : identifier (.char c :: xs) = (name,ys))
    (reserved : Spec.textKeywords.contains name) (other : name ∉ commandNames) :
    invalid (.char c :: xs) := by
  refine ⟨by rw [id]; exact other, ?_⟩
  rw [Spec.symbol]
  simp only [alpha,id,reserved]
  rfl

theorem nonletter (h : c.isAlpha = false) : invalid (.char c :: xs) := by
  constructor
  · have starts : ∀ s ∈ commandNames, (s.toList.head?.any Char.isAlpha) = true := by decide +kernel
    intro m
    specialize starts _ m
    change ((Spec.expand ((Token.char c :: xs).takeWhile (Measure.matchesChar Spec.wordChar))).toList.head?.any Char.isAlpha) = true at starts
    rw [List.takeWhile_cons] at starts
    split at starts
    · rename_i yes
      have ne : c ≠ ':' := fun eq => by subst c; contradiction
      simp [Spec.expand,String.toList_append,ne,h] at starts
    · contradiction
  · rw [Spec.symbol]
    simp only [h]
    rfl

theorem invalid_spec (cmd : Command w env)
    (stmt : (splitStatement (skipSeparators cmd.row.source.body)).1 = .char c :: xs)
    (bad : invalid (.char c :: xs)) : cmd.spec = cmd.error .syntaxError := by
  obtain ⟨unknown,symbol⟩ := bad
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [stmt]
  generalize name : identifier (.char c :: xs) = result at unknown ⊢
  obtain ⟨word,tail⟩ := result
  change word ∉ commandNames at unknown
  simp only
  split
  all_goals try exact False.elim (unknown (by decide))
  simp only [Spec.Session.assignment,Spec.Expression.target,symbol]
  rfl

end GWBasic.Proofs.Text.Statement
