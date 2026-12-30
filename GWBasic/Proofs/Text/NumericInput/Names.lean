import GWBasic.Proofs.Text.NumericInput.Targets
import GWBasic.Proofs.Text.NumericInput.Field
import GWBasic.Proofs.Interactive.Input.Separators

/-! Each pass walks the same validated target list. Reading a target either exposes the next comma or recovers the saved statement boundary. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Statement (Fragment Rest)
open Expression (Input args rest PointerAt)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf
open Spec (NumericType Request Variable)
variable {r : Fragment} {i : Fin 26} {kind : NumericType} {tail ds : Code}
  {names : List Variable} {req : Request} {stop : Nat}

structure Names (r : Fragment) (xs tail : Code) (names : List Variable) : Prop where
  tokens : Tokens xs
  input : Input r (spaces xs)
  parsed : ∃ n, parse n (spaces xs) = some names
  after : rest xs = tail

theorem Targets.start (h : Targets r last req xs s) : Names r xs req.resume.body req.names := by
  have clean : spaces xs = xs :=
    Entry.Flow.spaces_eq (fun eq => by
      obtain ⟨ys,e⟩ := Control.Path.symbol h.input.toTail.toTokens eq
      exact h.input.trimmed ys e)
  exact ⟨h.input.toTail.toTokens,by rw [clean];exact h.input,
    ⟨(args xs).length,by rw [clean];exact h.names⟩,h.tail⟩

theorem Names.nonempty (h : Names r xs tail names) : names ≠ [] := by
  apply Entry.Flow.Input.Names.nonempty (xs:=unpack xs) (tail:=tail)
  obtain ⟨n,ok⟩ := h.parsed
  exact ⟨⟨n,by rw [h.tokens.source]; exact ok⟩,h.after⟩

theorem Names.letter (h : Names r xs tail names) : Defaults.alpha (head (spaces xs)) := by
  obtain ⟨n,ok⟩ := h.parsed
  apply Classical.byContradiction
  intro no
  rw [invalid h.input no] at ok
  contradiction

inductive Remaining (r : Fragment) (tail : Code) : Code → List Variable → Prop where
  | last {xs : Code} (edge : Rest r xs tail) : Remaining r tail xs []
  | more {xs names : _} (h : Names r xs tail names) : Remaining r tail (.char ',' :: xs) names

theorem Names.restOf (h : Names r xs tail names) (read : Scalar.Parsed r (spaces xs) ys i kind) :
    ∃ rest, names = name i kind :: rest ∧ Remaining r tail ys rest := by
  have after := read.used.next.trans ((Expression.sameRest h.tokens).trans h.after)
  obtain ⟨n,ok⟩ := h.parsed
  cases n with
  | zero => contradiction
  | succ n =>
    by_cases done : Statement.delimiter (head ys)
    · rw [single read done] at ok
      rw [←after]
      exact ⟨[],(Option.some.inj ok).symm,.last (read.tail.finish (read.endOfStatement done) done)⟩
    by_cases comma : head ys = 44
    · obtain ⟨zs,eq⟩ := Control.Path.symbol read.tail.toTokens comma
      change ys = .char ',' :: zs at eq
      subst ys
      rw [another read] at ok
      obtain ⟨rest,p,e⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨input,used,_⟩ := read.punct (by decide)
      exact ⟨rest,e.symm,.more ⟨read.tail.toTokens.tail,input,⟨n,p⟩,
        (Expression.sameRest read.tail.toTokens.tail).symm.trans (used.next.trans after)⟩⟩
    rw [wrongSeparator read done comma] at ok
    contradiction

end GWBasic.Proofs.Text.NumericInput
