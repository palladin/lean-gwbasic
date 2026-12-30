import GWBasic.Proofs.Interactive.Display.Unsigned
import GWBasic.Proofs.Interactive.Tests

/-! Conditional branches during output must preserve both possible
device behaviours, ordinary output and EDIT capture. -/

namespace GWBasic.Proofs.Interactive.Entry.Display

open GWBasic.Core GWBasic.AArch64

theorem swap (b : Bool) (x y : Int64) :
    (if !b then x else y) = (if b then y else x) := by cases b <;> rfl

macro "check_skip " x:term:max y:term:max next:term:max : tactic => `(tactic| (
  refine Test.Checks.cons (next := $next) ?_ ?_
  · intro gas s
    rw [internal ($x _), internal ($y _)]
    exact congrArg (fun pc => segment gas pc _) (swap _ _ _)))

def Printable (bs : List UInt8) := ∀ b ∈ bs, 32 ≤ b.toNat ∧ b.toNat ≤ 126

theorem Printable.append {xs ys} (a : Printable xs) (b : Printable ys) : Printable (xs ++ ys) :=
  fun c hc => (List.mem_append.mp hc).elim (a c) (b c)

theorem Printable.line {xs} (h : Printable xs) : LineOK (xs.take capacity) :=
  ⟨List.length_take_le _ _, fun b hb => h b ((List.take_sublist _ _).subset hb)⟩

theorem padded_printable (k n : Nat) (lt : n < 10^k) : Printable (padded k n) := by
  induction k generalizing n with
  | zero => simp [Printable, padded]
  | succ k ih =>
    have d : n / 10^k < 10 := (Nat.div_lt_iff_lt_mul (by exact Nat.pow_pos (by decide))).mpr
      (by rwa [← Nat.pow_succ'])
    intro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · change 32 ≤ (n / 10^k + 48) % 256 ∧ (n / 10^k + 48) % 256 ≤ 126
      generalize n / 10^k = i at d ⊢
      omega
    · exact ih _ (Nat.mod_lt n (by exact Nat.pow_pos (by decide))) _ mem

theorem unsigned_printable (n : Nat) (le : n ≤ 65535) : Printable (encoded (toString n)) := by
  obtain ⟨k, _, width⟩ := digits16 le
  rw [width.bytes]
  exact padded_printable _ _ width.upper

theorem asciiByte : ∀ b : UInt8, b.toNat ≤ 126 →
    encoded (String.singleton (Char.ofNat b.toNat)) = [b] := by decide +kernel

theorem singleton {c : Char} (hi : c.toNat ≤ 126) :
    encoded (String.singleton c) = [c.toNat.toUInt8] := by
  have check := asciiByte c.toNat.toUInt8
  have h : c.toNat.toUInt8.toNat = c.toNat := by change c.toNat % 256 = _; omega
  rw [h, Char.ofNat_toNat] at check
  exact check hi

end GWBasic.Proofs.Interactive.Entry.Display
