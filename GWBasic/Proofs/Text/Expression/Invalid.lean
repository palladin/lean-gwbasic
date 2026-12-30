import GWBasic.Proofs.Text.Expression.Token
import GWBasic.Proofs.Text.Expression.Tagged

/-! Reject tokens that can never start a primary. This includes
statement keywords whose codes lie between function codes. -/

namespace GWBasic.Proofs.Text.Expression.Primary

open Interactive
open Control (Tokens)
open Interactive.Entry.Flow (head head_cons splitArgs split_cons)
open Statement (marker nameOf spelling)
open Spec (Code Token Keyword)
open Screen (Aligned)
open Record (unpack)

variable {xs : Code} {t : Token} {w : Spec.Workspace}

private theorem rejectUsing (valid : Tokens (.char (Char.ofNat 215) :: xs))
    (align : Aligned (.char (Char.ofNat 215) :: xs)) (n : Nat) :
    Spec.Expression.primary w (n+1) (args (.char (Char.ofNat 215) :: xs)) =
      throw (Spec.Error.basic .syntaxError) := by
  have name : Spec.identifier (.char 'U' :: .char 'S' :: .char 'I' :: .char 'N' :: .char 'G' :: args xs) = ("USING",args xs) :=
    (marker_name valid align (by decide)).1
  change Spec.Expression.primary w (n+1) (.char 'U' :: .char 'S' :: .char 'I' :: .char 'N' :: .char 'G' :: args xs) = _
  rw [Spec.Expression.primary]
  · simp only [name]
    rfl
  all_goals simp

private theorem rejectAnd (valid : Tokens (.char (Char.ofNat 238) :: xs))
    (align : Aligned (.char (Char.ofNat 238) :: xs)) (n : Nat) :
    Spec.Expression.primary w (n+1) (args (.char (Char.ofNat 238) :: xs)) =
      throw (Spec.Error.basic .syntaxError) := by
  have name : Spec.identifier (.char 'A' :: .char 'N' :: .char 'D' :: args xs) = ("AND",args xs) :=
    (marker_name valid align (by decide)).1
  change Spec.Expression.primary w (n+1) (.char 'A' :: .char 'N' :: .char 'D' :: args xs) = _
  rw [Spec.Expression.primary]
  · simp only [name]
    rfl
  all_goals simp

private theorem rejectOr (valid : Tokens (.char (Char.ofNat 239) :: xs))
    (align : Aligned (.char (Char.ofNat 239) :: xs)) (n : Nat) :
    Spec.Expression.primary w (n+1) (args (.char (Char.ofNat 239) :: xs)) =
      throw (Spec.Error.basic .syntaxError) := by
  have name : Spec.identifier (.char 'O' :: .char 'R' :: args xs) = ("OR",args xs) :=
    (marker_name valid align (by decide)).1
  change Spec.Expression.primary w (n+1) (.char 'O' :: .char 'R' :: args xs) = _
  rw [Spec.Expression.primary]
  · simp only [name]
    rfl
  all_goals simp

theorem invalid (valid : Tokens xs) (align : Aligned xs) (n : Nat)
    (none : Unary.conversion (head xs) = .none) (bad : kind (head xs) = .invalid) :
    Spec.Expression.primary w (n+1) (args xs) = throw (Spec.Error.basic .syntaxError) := by
  cases xs with
  | nil => contradiction
  | cons t xs =>
    rw [head_cons] at bad none
    cases t with
    | char c =>
      have test : ∀ b : UInt8, (b.toNat ≤ 126 ∨ marker b) → kind b = .invalid →
          b = 210 ∨ b = 215 ∨ b = 238 ∨ b = 239 := by decide +kernel
      have char := Statement.char_code valid.ok
      have known := valid.known c (by simp)
      have known' : c.toNat.toUInt8.toNat ≤ 126 ∨ marker c.toNat.toUInt8 :=
        known.imp_left fun h => by rw [Entry.Store.Extended.printable_byte (valid.ok c (by simp))];exact h
      change kind c.toNat.toUInt8 = .invalid at bad
      rcases test _ known' bad with h|h|h|h <;> rw [h] at char <;> rw [←char] at valid align ⊢
      · exact spc valid align n
      · exact rejectUsing valid align n
      · exact rejectAnd valid align n
      · exact rejectOr valid align n
    | keyword k =>
      have e : args (.keyword k :: xs) = .keyword k :: args xs := rfl
      rw [e]
      cases k <;> first | contradiction | rfl
    | numeric v =>
      cases v <;> simp [Entry.Store.tag,tokenBytes,Spec.Value.kind] at bad <;> contradiction
    | _ => contradiction

end GWBasic.Proofs.Text.Expression.Primary
