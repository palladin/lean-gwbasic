import GWBasic.Proofs.Interactive.Store

/-! The scanner uppercases names but preserves literal text in strings,
comments and DATA. It emits integer tokens only for small unsigned
literals. A running statement is always entered in ordinary code. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open Spec (Code Token Keyword spaces wordChar)
open Spec.Tokenizer

inductive ContextMode
  | code | quoted | fields | fieldString | remark
  deriving DecidableEq

namespace Lexical

def field (q : Bool) : ContextMode := if q then .fieldString else .fields

def stepMode : ContextMode → Token → ContextMode
  | .code, .char '"' => .quoted
  | .code, .char '\'' | .code, .keyword .rem => .remark
  | .code, .keyword .data => .fields
  | .quoted, .char '"' | .fields, .char ':' => .code
  | .fields, .char '"' => .fieldString
  | .fieldString, .char '"' => .fields
  | mode, _ => mode

def notLower : Code → Prop
  | .char c :: _ => c.isLower = false
  | _ => True

def allowed (mode : ContextMode) (x : Token) (xs : Code) : Prop :=
  match x with
  | .char c => mode = ContextMode.code → c.isLower = false
  | .keyword _ => mode = ContextMode.code ∧ notLower xs
  | .numeric (.integer n) => mode = ContextMode.code ∧ n.toUInt16.toNat < 32768
  | _ => mode = ContextMode.code

end Lexical

open Lexical (stepMode allowed notLower)

def Shape : ContextMode → Code → Prop
  | _, [] => True
  | mode, x :: xs => allowed mode x xs ∧ Shape (stepMode mode x) xs

variable {x : Token} {xs ys ts : Code} {mode : ContextMode} {c : Char} {cs ds : List Char}

@[simp] theorem Shape.empty : Shape mode [] := trivial
theorem Shape.step (h : Shape mode (x :: xs)) : Shape (stepMode mode x) xs := h.2
theorem Shape.head (h : Shape mode (x :: xs)) : allowed mode x xs := h.1

theorem Shape.upper (h : Shape .code xs) : notLower xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    cases x with
    | char c => exact h.head rfl
    | _ => trivial

theorem Shape.char (h : Shape mode (.char c :: xs)) (plain : mode = ContextMode.code) :
    c.isLower = false := h.head plain

theorem Shape.literal (h : Shape mode (x :: xs)) (other : mode ≠ .code) : ∃ c, x = .char c := by
  cases x with
  | char c => exact ⟨_, rfl⟩
  | numeric v => cases v <;> simp [Shape, allowed, other] at h
  | _ => simp [Shape, allowed, other] at h

theorem Shape.spaces (h : Shape .code xs) : Shape .code (Spec.spaces xs) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [Spec.spaces, List.dropWhile_cons]
    split
    · rename_i eq; obtain rfl := beq_iff_eq.mp eq
      exact ih h.step
    · exact h

theorem Shape.separators (h : Shape .code xs) : Shape .code (Spec.Parser.skipSeparators xs) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [Spec.Parser.skipSeparators, List.dropWhile_cons]
    split
    · rename_i eq; simp at eq
      rcases eq with rfl | rfl <;> exact ih h.step
    · exact h

namespace Lexical

theorem regular (h : c.isLower = false) (q : c ≠ '"') (a : c ≠ '\'')
    (rest : Shape .code xs) : Shape .code (.char c :: xs) := by
  simp [Shape, allowed, stepMode, h, q, a, rest]

theorem keyword {k : Keyword} (r : k ≠ .rem) (d : k ≠ .data) (h : Shape .code xs) :
    Shape .code (.keyword k :: xs) := by
  rw [Shape, allowed]
  exact ⟨⟨rfl, h.upper⟩, by simpa [stepMode, r, d] using h⟩

theorem upper (c : Char) : c.toUpper.isLower = false := by
  unfold Char.toUpper Char.isLower
  simp only [UInt32.le_iff_toNat_le, ge_iff_le, show 'a'.val.toNat = 97 from rfl, show 'z'.val.toNat = 122 from rfl]
  split <;> simp only [UInt32.toNat_add, show ('A'.val - 'a'.val).toNat = 4294967264 from rfl,
    Bool.and_eq_false_iff, decide_eq_false_iff_not] <;> omega

theorem upper_eq {d : Char} (h : c.toUpper = d) (low : d.toNat < 65) : c = d := by
  unfold Char.toUpper at h
  split at h
  · rename_i range
    rw [← h] at low
    change (c.val + ('A'.val - 'a'.val)).toNat < 65 at low
    simp only [UInt32.le_iff_toNat_le, show 'a'.val.toNat = 97 from rfl, show 'z'.val.toNat = 122 from rfl,
      UInt32.toNat_add, show ('A'.val - 'a'.val).toNat = 4294967264 from rfl] at range low
    omega
  · exact h

theorem name (ok : ∀ c ∈ cs, c ≠ '"' ∧ c ≠ '\'') (rest : Shape .code xs) :
    Shape .code (cs.map (Token.char ∘ Char.toUpper) ++ xs) := by
  induction cs with
  | nil => exact rest
  | cons c cs ih =>
    have ⟨q, a⟩ := ok c (by simp)
    exact regular (upper c) (fun eq => q (upper_eq eq (by decide)))
      (fun eq => a (upper_eq eq (by decide))) (ih (fun d hd => ok d (by simp [hd])))

theorem taken {p : Char → Bool} (h : c ∈ cs.takeWhile p) : p c := by
  induction cs with
  | nil => contradiction
  | cons d cs ih =>
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact ih h
    · contradiction

theorem drop_taken (p : Char → Bool) (cs : List Char) :
    cs.drop (cs.takeWhile p).length = cs.dropWhile p := by
  conv => lhs; arg 2; rw [← List.takeWhile_append_dropWhile (p := p) (l := cs)]
  rw [List.drop_left]

structure Resume (cs : List Char) (xs : Code) : Prop where
  shape : Shape .code xs
  empty : cs = [] → xs = []
  colon : ∀ rest, cs = ':' :: rest → xs = [] ∨ ∃ ys, xs = .char ':' :: ys

end Lexical

end GWBasic.Proofs.Interactive.Entry.Flow
