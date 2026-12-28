import GWBasic.Proofs.Interactive.Expression.Read

/-! Digit decoding at token boundaries. An octal or hex literal can
cover the entire unsigned word before it is read back as Int16. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter trailingError)
open Packed

namespace Radix

open Spec.Parser (unsigned digit)

inductive Base where
  | decimal | octal | hex
  deriving DecidableEq

def Base.radix : Base → Nat
  | .decimal => 10
  | .octal => 8
  | .hex => 16

def Base.limit : Base → Nat
  | .decimal => 32768
  | _ => 65536

def decode (r : Base) (b : UInt8) := digit r.radix (.char (Char.ofNat b.toNat))

def result (r : Base) (n : Nat) (xs : Code) : Result :=
  let (value, rest) := unsigned r.radix n (splitArgs xs).1
  if value < r.limit then check rest (.integer value.toInt16) else .error .overflow

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {budget : Nat} {kind : Option NumericType} {finish : Finish}
variable {r : Base} {b : UInt8} {d : Nat} {original : Code}

theorem decimalDigit : ∀ b : UInt8,
    decode .decimal b = if Reader.digit b then some (b.toNat-48) else none := by decide +kernel

theorem limits (r : Base) : 1 ≤ r.radix ∧ r.radix ≤ 16 ∧ r.limit ≤ 65536 := by
  cases r <;> decide

private theorem ascii : ∀ (b : UInt8), (decode .decimal b).isSome ∨ (decode .octal b).isSome ∨
    (decode .hex b).isSome → 48 ≤ b.toNat ∧ b.toNat < 58 ∨ 65 ≤ b.toNat ∧ b.toNat < 71 := by
  decide +kernel

theorem range (h : decode r b = some d) :
    48 ≤ b.toNat ∧ b.toNat < 58 ∨ 65 ≤ b.toNat ∧ b.toNat < 71 := by
  apply ascii
  cases r with
  | decimal => exact .inl (by rw [h]; rfl)
  | octal => exact .inr (.inl (by rw [h]; rfl))
  | hex => exact .inr (.inr (by rw [h]; rfl))

theorem small (h : decode r b = some d) : d < r.radix := by
  have bound : ∀ b : UInt8, (decode r b).all (· < r.radix) := by cases r <;> decide +kernel
  specialize bound b
  rw [h] at bound
  exact of_decide_eq_true bound

theorem monotone (r : Base) (xs : Code) (n : Nat) : n ≤ (unsigned r.radix n xs).1 := by
  induction xs generalizing n with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases eq : x = .char ' '
    · subst x; exact ih n
    rw [unsigned]
    · cases digit r.radix x with
      | none => exact Nat.le_refl _
      | some v =>
        exact Nat.le_trans (Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ (limits r).1))
          (ih (n*r.radix+v))
    · exact eq

theorem overflow (xs : Code) (bad : r.limit ≤ n) : result r n xs = .error .overflow := by
  unfold result
  exact ite_eq_right (Nat.not_lt.mpr (Nat.le_trans bad (monotone _ _ _)))

theorem skipSpaces (r : Base) (n : Nat) (xs : Code) :
    unsigned r.radix n (spaces xs) = unsigned r.radix n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = .char ' '
    · subst x; exact ih
    simp [spaces, h]

theorem consume (ok : Store.CodeOK xs) (valid : decode r (head xs) = some d) :
    ∃ c ys, xs = .char c :: ys ∧ Lexical.stepMode .code (.char c) = .code ∧ Consumed xs ys ∧
      ∀ n, result r n xs = result r (n*r.radix+d) (spaces ys) := by
  have allowed := range valid
  obtain ⟨ys, eq⟩ := (head_char (b := head xs) ok (by omega) (by omega)).mp rfl
  let c := Char.ofNat (head xs).toNat
  have code : c.toNat = (head xs).toNat := Reader.char_code _
  have no : c ≠ ':' ∧ c ≠ '\'' ∧ c ≠ '"' ∧ c ≠ ' ' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at code <;> simp at code <;> omega
  have ordinary : Lexical.stepMode .code (.char c) = .code := by simp [Lexical.stepMode, no.2.1, no.2.2.1]
  have sub := Consumed.one (.char c) ys (by simp [no.1]) (by simp [no.2.1]) (by simp [no.2.2.1])
  have split : (splitArgs xs).1 = .char c :: (splitArgs ys).1 := by
    change xs = .char c :: ys at eq
    rw [eq, split_cons _ (by simp [no.1]) (by simp [no.2.1]) (by simp [no.2.2.1])]
  refine ⟨c, ys, eq, ordinary, eq.symm ▸ sub, ?_⟩
  intro n
  have val : digit r.radix (.char c) = some d := valid
  unfold result
  rw [split, split_spaces]
  dsimp only
  rw [skipSpaces, unsigned]
  · rw [val]
  · exact fun e => no.2.2.2 (Token.char.inj e)

private theorem nextDigit (ok : Store.CodeOK xs) (r : Base) :
    (splitArgs xs).1.head?.bind (digit r.radix) = decode r (head xs) := by
  cases xs with
  | nil => cases r <;> rfl
  | cons x xs =>
    rw [head_cons, splitArgs, Spec.Parser.splitStatement.split]
    split
    · rename_i h; simp at h; subst x; cases r <;> rfl
    split
    · rename_i h; simp at h; subst x; cases r <;> rfl
    dsimp only [List.head?_cons, Option.bind_some]
    cases x with
    | char c =>
      have eq : (Store.tag (.char c)).toNat = c.toNat := Store.printable_byte (ok c (by simp))
      rw [decode, eq, Char.ofNat_toNat]
    | keyword k =>
      have high := high_keyword k
      cases eq : decode r (Store.tag (.keyword k)) with
      | none => rfl
      | some d => have h := range eq; change 128 ≤ (Store.tag (.keyword k)).toNat at high; omega
    | numeric v => cases v <;> cases r <;> rfl
    | hex | octal => cases r <;> rfl

theorem stopDigit (ok : Store.CodeOK xs) (free : spaces xs = xs)
    (last : decode r (head xs) = none) (fit : n < r.limit) :
    result r n xs = check (splitArgs xs).1 (.integer n.toInt16) := by
  have empty := (nextDigit ok r).trans last
  have eq := split_spaces xs
  rw [free] at eq
  have clean : spaces (splitArgs xs).1 = (splitArgs xs).1 := (congrArg Prod.fst eq.symm)
  have done : unsigned r.radix n (splitArgs xs).1 = (n, (splitArgs xs).1) := by
    generalize (splitArgs xs).1 = args at *
    cases args with
    | nil => rfl
    | cons x xs =>
      change digit r.radix x = none at empty
      rw [unsigned]
      · rw [empty]
      · exact fun e => space_free _ xs (by rw [clean, e])
  rw [result, done]; exact ite_eq_left fit

end Radix

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
