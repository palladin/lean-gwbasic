import GWBasic.Proofs.Text.Reserved

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Names

open AArch64 Reader
open Spec.Tokenizer (chunk nextMode)
open Text (wordByte chunkBytes)

variable {w : Environment} {n i gas reserve : Nat} {xs out name : List UInt8}
  {target : Bool} {s : CPU.State} {b : UInt8} {choice : Option Spec.Keyword}

/-- Keywords in the first table already have a byte representation.
An ordinary identifier retains its spelling after both tables miss. -/
private def Unchanged (ts : Spec.Code) : Prop :=
  ∀ c mode tail, chunkBytes c ts = ts.flatMap tokenBytes ∧
    nextMode mode c ts tail Spec.textKeywords = nextMode mode c ts tail

private theorem keyword_unchanged (k : Spec.Keyword) (ts : Spec.Code) :
    Unchanged (.keyword k :: ts) := by
  intro c mode tail
  refine ⟨?_, rfl⟩
  simp [chunkBytes, wordByte]

private theorem name_unchanged (miss : reserved name = none) : Unchanged (tokens name) := by
  intro c mode tail
  have absent : wordByte (tokens name) = none := by
    cases name with
    | nil => rfl
    | cons h t =>
      change (Interpreter.textKeywords.find? (·.word == Spec.expand (tokens (h :: t)))).map
        (·.token.toUInt8) = none
      rw [expanded]
      exact congrArg (Option.map (fun k : Interpreter.Keyword => k.token.toUInt8)) miss
  refine ⟨by simp [chunkBytes, absent], ?_⟩
  have no : Spec.textKeywords.contains (Spec.expand (tokens name)) = false := by
    rw [expanded, reserved_mode, miss]; rfl
  unfold nextMode
  split <;> first | rfl | (rw [no]; simp)

private theorem resolve_unchanged (absent : choice = none → reserved name = none) :
    Unchanged (resolve name xs choice).1 := by
  cases choice with
  | none =>
    rw [resolve]
    split
    · exact keyword_unchanged _ _
    · exact name_unchanged (absent rfl)
  | some k =>
    cases k <;> first | exact keyword_unchanged _ _ | skip
    intro c mode tail
    have e : wordByte [.char ':', .keyword .otherwise] = none := by decide +kernel
    change chunkBytes c [.char ':', .keyword .otherwise] = _ ∧ _
    exact ⟨by simp [chunkBytes, e, resolve], rfl⟩

def Encoded (w : Environment) (n : Nat) (b : UInt8) (xs out name : List UInt8)
    (target : Bool) (reserve : Nat) (choice : Option Spec.Keyword) (run : Outcome) : Prop :=
  ∃ (ts : Spec.Code) (tail : List UInt8) (actual : Bool), tail.length ≤ xs.length ∧
    resolve name xs choice = (ts, chars tail) ∧
    ModeOK (nextMode target (char b) ts (chars tail) Spec.textKeywords) actual tail ∧
    Reached w n tail (out ++ chunkBytes (char b) ts) actual textpc%L.scan
      (reserve + allowance tail) run

theorem promote {run} (h : Resolved w n b xs out name target reserve choice run)
    (absent : choice = none → reserved name = none) :
    Encoded w n b xs out name target reserve choice run := by
  obtain ⟨ts, tail, actual, bound, spec, mode, run⟩ := h
  have same := resolve_unchanged (xs := xs) absent (char b) target (chars tail)
  rw [spec] at same
  obtain ⟨bytes, flag⟩ := same
  exact ⟨ts, tail, actual, bound, spec, by rwa [flag], by rwa [bytes]⟩

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Names
