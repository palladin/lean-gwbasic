import GWBasic.Proofs.Interactive.Control.Split

/-! Read line references in a tokenized statement. Unlike an initial
line number, the source argument ends at an unquoted delimiter. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open Spec (Code Token spaces lineNumber)
open Reader (digit)
open Store (CodeOK tag)

def nextDigit (xs : Code) := xs.head?.bind (·.digit?)

def digitValue (xs : Code) := (head xs).toNat - 48

variable {xs : Code} {n : Nat}

theorem split_digit (ok : CodeOK xs) :
    nextDigit (splitArgs xs).1 = if digit (head xs) then some (digitValue xs) else none := by
  cases xs with
  | nil => exact (ite_eq_right (by decide)).symm
  | cons x xs =>
    rw [head_cons, splitArgs, Spec.Parser.splitStatement.split]
    split
    · rename_i h; simp at h; subst x; exact (ite_eq_right (by decide)).symm
    split
    · rename_i h; simp at h; subst x; exact (ite_eq_right (by decide)).symm
    dsimp only [nextDigit, List.head?_cons, Option.bind_some]
    cases x with
    | char c =>
      have eq : (tag (.char c)).toNat = c.toNat := Store.printable_byte (ok c (by simp))
      rw [digitValue, head_cons]
      conv => lhs; rw [← Char.ofNat_toNat c, ← eq, Reader.token_digit]
    | keyword k =>
      have high := high_keyword k
      have ne : ¬ digit (tag (.keyword k)) := by
        change ¬digit (keywordByte k); unfold digit; omega
      rw [ite_eq_right ne]; rfl
    | numeric v =>
      cases v <;> rw [ite_eq_right (by change ¬ digit _; unfold digit; simp [tag, tokenBytes, Spec.Value.kind])] <;> rfl
    | hex | octal => rw [ite_eq_right (by decide)]; rfl

theorem digit_token (ok : CodeOK xs) (d : digit (head xs)) :
    ∃ c tail, xs = .char c :: tail ∧ (Token.char c).digit? = some (digitValue xs) ∧
      (splitArgs xs).1 = .char c :: (splitArgs tail).1 ∧ (splitArgs xs).2 = (splitArgs tail).2 := by
  obtain ⟨tail, eq⟩ := head_digit ok d
  let c := Char.ofNat (head xs).toNat
  have ne : c ≠ ':' ∧ c ≠ '\'' ∧ c ≠ '"' := by
    have test : ∀ b : UInt8, digit b → Char.ofNat b.toNat ≠ ':' ∧
        Char.ofNat b.toNat ≠ '\'' ∧ Char.ofNat b.toNat ≠ '"' := by decide +kernel
    exact test _ d
  have split : splitArgs xs = (.char c :: (splitArgs tail).1, (splitArgs tail).2) := by
    change xs = .char c :: tail at eq
    rw [eq, split_cons _ (by simp [ne.1]) (by simp [ne.2.1]) (by simp [ne.2.2])]
  refine ⟨c, tail, eq, ?_, by rw [split], by rw [split]⟩
  rw [show c = _ from rfl, Reader.token_digit, ite_eq_left d]
  rfl

def numberFrom (n : Nat) (xs : Code) :=
  let args := (splitArgs xs).1
  let (value, rest) := lineNumber.readMore n args args
  (value, spaces rest)

def reference (xs : Code) :=
  (lineNumber (splitArgs xs).1).map (fun (n, tail) => (n, spaces tail))

theorem reference_start (ok : CodeOK xs) (d : digit (head xs)) :
    reference xs = some (numberFrom (digitValue xs) xs.tail) := by
  obtain ⟨c, tail, eq, val, split, _⟩ := digit_token ok d
  rw [reference, split, lineNumber]
  rw [val, eq]; rfl

theorem reference_none (ok : CodeOK xs) (d : ¬ digit (head xs)) :
    lineNumber (splitArgs xs).1 = none := by
  have no := split_digit ok
  rw [ite_eq_right d] at no
  cases eq : (splitArgs xs).1 with
  | nil => rfl
  | cons x tail =>
    rw [eq] at no
    change x.digit? = none at no
    rw [lineNumber]
    simp [no]

private theorem readSpaces (xs last : Code) (n : Nat) :
    lineNumber.readMore n xs last = lineNumber.readMore n (spaces xs) last := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [spaces, List.dropWhile_cons]
    split
    · rename_i eq; obtain rfl := beq_iff_eq.mp eq
      rw [lineNumber.readMore]
      split
      · rw [lineNumber.readMore.eq_def, ite_eq_left (by assumption)]
      · exact ih
    · rfl

private theorem readStep (xs last : Code) (n : Nat) (free : ∀ tail, xs ≠ .char ' ' :: tail) :
    lineNumber.readMore n xs last =
    if n ≥ 6553 then (n, last) else
      match nextDigit xs with
      | none => (n, last)
      | some d => lineNumber.readMore (10*n+d) xs.tail xs.tail := by
  cases xs with
  | nil => rw [lineNumber.readMore]; rfl
  | cons x xs =>
    have ns : x ≠ .char ' ' := by intro h; exact free xs (by rw [h])
    rw [lineNumber.readMore]
    · simp [nextDigit]; split <;> first | rfl | cases x.digit? <;> rfl
    · simp [ns]

theorem numberFrom_step (n : Nat) (ok : CodeOK xs) :
    numberFrom n xs =
      if n < 6553 ∧ digit (head (spaces xs)) then
        numberFrom (10*n + digitValue (spaces xs)) (spaces xs).tail
      else (n, (splitArgs (spaces xs)).1) := by
  have ok' := ok.sub (show spaces xs ⊆ xs from List.dropWhile_subset _)
  have skip : spaces (splitArgs xs).1 = (splitArgs (spaces xs)).1 := by rw [split_spaces]
  have free := space_free (splitArgs xs).1
  rw [skip] at free
  dsimp only [numberFrom]
  rw [readSpaces, skip, readStep _ _ _ free, split_digit ok']
  by_cases high : n ≥ 6553
  · rw [ite_eq_left high, ite_eq_right (by omega)]; simp [skip]
  rw [ite_eq_right high]
  by_cases d : digit (head (spaces xs))
  · obtain ⟨c, tail, eq, _, split, _⟩ := digit_token ok' d
    rw [ite_eq_left d, ite_eq_left ⟨by omega, d⟩, split, eq, List.tail_cons]
    rfl
  · rw [ite_eq_right d, ite_eq_right (fun h => d h.2)]
    simp [skip]

end GWBasic.Proofs.Interactive.Entry.Flow
