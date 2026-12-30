import GWBasic.Proofs.Interactive.Decimal.Reference
import GWBasic.Proofs.Interactive.Lexical.Scan

/-! A floating token needs at least two source characters. Charging
two units to it and one to every other token gives a useful bound
for an entire listing, including numeric display. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open Spec (Code Token Keyword spaces wordChar)
open Spec.Tokenizer

def tokenWeight : Token → Nat
  | .numeric (.single _) | .numeric (.double _) => 2
  | _ => 1

def weight (xs : Code) := (xs.map tokenWeight).sum

@[simp] theorem weight_cons (x : Token) (xs : Code) : weight (x :: xs) = tokenWeight x + weight xs := by
  simp [weight]

@[simp] theorem weight_append (xs ys : Code) : weight (xs ++ ys) = weight xs + weight ys := by
  simp [weight]

@[simp] theorem weight_chars (cs : List Char) : weight (cs.map Token.char) = cs.length := by
  induction cs <;> simp_all [weight, tokenWeight, Nat.add_comm]

theorem length_le_weight (xs : Code) : xs.length ≤ weight xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have : 1 ≤ tokenWeight x := by
      cases x with
      | numeric v => cases v <;> simp [tokenWeight]
      | _ => exact Nat.le_refl _
    rw [List.length_cons, weight_cons]; omega

namespace Lexical

variable {x : Token} {xs ys ts : Code} {mode : ContextMode} {c : Char} {cs ds : List Char}
theorem digits_spec (cs : List Char) : (digits cs).1.length + (digits cs).2.length ≤ cs.length ∧
    ∀ c ∈ (digits cs).1, c.isDigit := by
  induction cs with
  | nil => simp [digits]
  | cons c cs ih =>
    rw [digits]
    generalize digits cs = z at *
    obtain ⟨ds, rest⟩ := z
    dsimp only at ih
    obtain ⟨le, all⟩ := ih
    split
    · rename_i d
      simp only [List.length_cons]
      refine ⟨by omega, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact d
      · exact all _ mem
    split
    · dsimp only
      split
      · simp
      · exact ⟨by simp; omega, all⟩
    · simp

theorem digits_length (cs : List Char) : (digits cs).2.length ≤ cs.length := by
  have := (digits_spec cs).1
  omega

theorem suffix_size (cs : List Char) :
    (suffix cs).2.length ≤ cs.length ∧ ((suffix cs).2.length = cs.length → (suffix cs).1 = {}) := by
  have exp (ys : List Char) : (exponent ys).2.length ≤ ys.length := by
    have dropPercent (zs : List Char) :
        (match zs.dropWhile (· == ' ') with
          | '%' :: more => more
          | _ => zs).length ≤ zs.length := by
      have le := (List.dropWhile_sublist (p := (· == ' ')) (l := zs)).length_le
      split
      · rename_i eq; rw [eq, List.length_cons] at le; omega
      · exact Nat.le_refl _
    dsimp only [exponent]
    refine Nat.le_trans (dropPercent _) (Nat.le_trans (digits_length _) ?_)
    split <;> simp
  have le := (List.dropWhile_sublist (p := (· == ' ')) (l := cs)).length_le
  unfold suffix
  generalize cs.dropWhile (· == ' ') = rest at *
  split
  · simp only [List.length_cons] at le ⊢; exact ⟨by omega, fun _ => trivial⟩
  · simp only [List.length_cons] at le ⊢; exact ⟨by omega, by intro; omega⟩
  · simp only [List.length_cons] at le ⊢; exact ⟨by omega, by intro; omega⟩
  · rename_i c ys _ _ _
    simp only [List.length_cons] at le
    dsimp only
    split
    · exact ⟨Nat.le_refl _, fun _ => rfl⟩
    split
    · have := exp ys
      exact ⟨by dsimp only; omega, by dsimp only; intro; omega⟩
    · exact ⟨Nat.le_refl _, fun _ => rfl⟩
  · exact ⟨Nat.le_refl _, fun _ => rfl⟩

theorem reprint_digits (ok : ∀ c ∈ cs, c.isDigit) :
    (toString (coefficient cs)).toList =
      Reader.chars (Scan.Decimal.reference (cs.map (fun c => c.toNat.toUInt8))) := by
  let bs := cs.map (fun c => c.toNat.toUInt8)
  have small (c) (mem : c ∈ cs) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
    Char.isDigit_iff_toNat.mp (ok c mem)
  have dig : ∀ b ∈ bs, Reader.digit b := by
    intro b hb
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp hb
    have := small c mem
    change 48 ≤ c.toNat % 256 ∧ c.toNat % 256 < 58
    omega
  have eq : Reader.chars bs = cs := by
    unfold Reader.chars bs
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id _)
    intro c hc
    have := small c hc
    change Char.ofNat (c.toNat % 256) = c
    rw [Nat.mod_eq_of_lt (by omega), Char.ofNat_toNat]
  have source := Scan.Decimal.reference_spec dig
  rw [eq] at source
  exact source

theorem reprint (ok : ∀ c ∈ cs, c.isDigit) (ne : cs ≠ []) :
    (toString (coefficient cs)).toList.length ≤ cs.length := by
  have length : (cs.map fun c => c.toNat.toUInt8).length = cs.length := List.length_map _
  rw [reprint_digits ok, Reader.chars, List.length_map, Scan.Decimal.reference]
  split
  · have := List.length_pos_iff.mpr ne
    exact this
  · rw [← length]; exact (List.dropWhile_sublist _).length_le

end Lexical

end GWBasic.Proofs.Interactive.Entry.Flow
