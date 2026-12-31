import GWBasic.Proofs.Text.Expression.KeySpec
import GWBasic.Proofs.Text.Control.Marker

/-! Classify the packed primary byte before any operand is evaluated. -/

namespace GWBasic.Proofs.Text.Expression.Primary

open Interactive
open Control (Tokens)
open Interactive.Entry.Flow (head)
open Statement (spelling)
open Spec (Code)
open Screen (Aligned)

variable {xs : Code} {w : Spec.Workspace}

inductive Kind where
  | literal | variable | key | call | number | invalid
  deriving DecidableEq, Repr

def kind (b : UInt8) : Kind :=
  if b = 34 then .literal
  else if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then .variable
  else if b = 209 then .key
  else if b = 204 ∨ b = 205 ∨ b = 207 ∨ b = 210 then .invalid
  else if b.toNat < 200 then .number
  else if b.toNat < 214 then .call
  else .invalid

theorem key_iff (valid : Tokens xs) :
    kind (head xs) = .key ↔ ∃ ys, xs = key :: ys := by
  have table : ∀ b : UInt8, kind b = .key ↔ b = 209 := by decide +kernel
  rw [table]
  exact ⟨fun hit => valid.character hit, by rintro ⟨ys, rfl⟩; rfl⟩

theorem quote_iff (valid : Tokens xs) :
    kind (head xs) = .literal ↔ ∃ ys, xs = .char '"' :: ys := by
  have table : ∀ b : UInt8, kind b = .literal ↔ b = 34 := by decide +kernel
  rw [table]
  exact ⟨fun hit => valid.character hit, by rintro ⟨ys, rfl⟩; rfl⟩

theorem spc (valid : Tokens (.char (Char.ofNat 210) :: xs))
    (align : Aligned (.char (Char.ofNat 210) :: xs)) (n : Nat) :
    Spec.Expression.primary w (n+1) (args (.char (Char.ofNat 210) :: xs)) =
      throw (Spec.Error.basic .syntaxError) := by
  have name : Spec.identifier (.char 'S' :: .char 'P' :: .char 'C' :: args xs) = ("SPC",args xs) :=
    (marker_name valid align (by decide)).1
  change Spec.Expression.primary w (n+1) (.char 'S' :: .char 'P' :: .char 'C' :: args xs) = _
  rw [Spec.Expression.primary]
  · simp only [name]
    rfl
  all_goals simp

end GWBasic.Proofs.Text.Expression.Primary
