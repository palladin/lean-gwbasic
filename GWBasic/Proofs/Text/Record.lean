import GWBasic.Proofs.Text.Dispatch

/-! Text-mode records use one byte for a reserved word. A logical record
keeps ordinary BASIC tokens and represents a compressed word by a
character above the ASCII range. It is an intermediate proof object. -/

namespace GWBasic.Proofs.Text.Record

open AArch64 Interactive Spec.Tokenizer
open Spec (Code Token spaces)
open Interactive.Entry.Reader (chars)

def unit (first : Char) (ts : Code) : Code :=
  match if first.isAlpha then wordByte ts else none with
  | none => ts
  | some b => [.char (Char.ofNat b.toNat)]

def pack : Nat → Bool → List Char → Code
  | 0, _, _ | _, _, [] => []
  | n+1, target, first :: rest =>
    let (ts, tail, _) := chunk target first rest
    unit first ts ++ pack n (nextMode target first ts tail Spec.textKeywords) tail

theorem unit_bytes (first : Char) (ts : Code) :
    (unit first ts).flatMap tokenBytes = chunkBytes first ts := by
  unfold unit chunkBytes
  cases (if first.isAlpha then wordByte ts else none) with
  | none => rfl
  | some b =>
    change [(Char.ofNat b.toNat).toNat.toUInt8] = [b]
    rw [Interactive.Entry.Reader.char_code]; simp

theorem pack_bytes (fuel : Nat) (target : Bool) (cs : List Char) :
    (pack fuel target cs).flatMap tokenBytes = stream fuel target cs := by
  induction fuel generalizing target cs with
  | zero => rfl
  | succ n ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [pack, stream]
      dsimp only
      rw [List.flatMap_append, unit_bytes, ih]

theorem marker {ts : Code} {b : UInt8} (h : wordByte ts = some b) :
    128 ≤ b.toNat ∧ (Spec.expand ts).toList.all (· == ' ') = false := by
  have valid : ∀ k ∈ Interpreter.textKeywords,
      128 ≤ k.token.toUInt8.toNat ∧ k.word.toList.all (· == ' ') = false := by decide +kernel
  unfold wordByte at h
  split at h
  · generalize eq : Interpreter.textKeywords.find? _ = kw at h
    cases kw with
    | none => contradiction
    | some k =>
      have word := List.find?_some eq
      rw [beq_iff_eq] at word
      obtain rfl := Option.some.inj h
      rw [← word]
      exact valid _ (List.mem_of_find?_eq_some eq)
  · contradiction

private theorem blanks (ts : Code) (h : (spaces ts).isEmpty) :
    (Spec.expand ts).toList.all (· == ' ') = true := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [spaces, List.dropWhile_cons] at h
    split at h
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      simpa [Spec.expand] using ih h
    · contradiction

theorem unit_empty (first : Char) (ts : Code) :
    (spaces (unit first ts)).isEmpty = (spaces ts).isEmpty := by
  unfold unit
  split
  · rfl
  · rename_i b eq
    split at eq
    · obtain ⟨large, name⟩ := marker eq
      have ne : Char.ofNat b.toNat ≠ ' ' := by
        intro same
        have code := congrArg Char.toNat same
        rw [Interactive.Entry.Reader.char_code] at code
        change b.toNat = 32 at code
        omega
      have nonempty : (spaces ts).isEmpty = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have := blanks ts h
        simp [name] at this
      rw [nonempty]
      simp [spaces, ne]
    · contradiction

theorem empty_append (ts us : Code) :
    (spaces (ts ++ us)).isEmpty = ((spaces ts).isEmpty && (spaces us).isEmpty) := by
  unfold spaces
  rw [List.dropWhile_append]
  cases ts.dropWhile (· == Token.char ' ') <;> rfl

theorem pack_empty (fuel : Nat) (target : Bool) (cs : List Char) :
    (spaces (pack fuel target cs)).isEmpty =
      (spaces (scanLine.loop Spec.textKeywords fuel target cs).1).isEmpty := by
  induction fuel generalizing target cs with
  | zero => rfl
  | succ n ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [pack, scanLine.loop]
      dsimp only
      rw [empty_append, empty_append, unit_empty, ih]

variable {packed s m line}

def body (c : AtCommand packed s m line) :=
  pack c.source.text.length false (chars c.source.text)

theorem encoded (c : AtCommand packed s m line) :
    (body c).flatMap tokenBytes = bytes c.source := pack_bytes ..

theorem deletion (c : AtCommand packed s m line) :
    (spaces (body c)).isEmpty = (spaces (tokens c.scanner).1).isEmpty := by
  rw [token_source c.source]
  exact pack_empty ..

end GWBasic.Proofs.Text.Record
