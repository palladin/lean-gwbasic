import GWBasic.Proofs.Text.Word

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Names

open AArch64 Reader
open Spec.Tokenizer (chunk nextMode)
open Text (wordByte chunkBytes)

variable {w : Environment} {n i gas reserve : Nat} {xs out name : List UInt8}
  {target : Bool} {s : CPU.State} {b : UInt8} {k : Interpreter.Keyword}

private theorem compressed (start : tokenPC b = textpc%L.word)
    (hit : reserved (upper b :: name) = some k) :
    chunkBytes (char b) (tokens (upper b :: name)) = [keyByte k] ∧
    nextMode target (char b) (tokens (upper b :: name)) (chars xs) Spec.textKeywords = false := by
  obtain ⟨alpha, _, _, _, _, _, _, colon⟩ := first_letter b start
  have found : wordByte (tokens (upper b :: name)) = some (keyByte k) := by
    change (Interpreter.textKeywords.find? (·.word == Spec.expand (tokens (upper b :: name)))).map
      (·.token.toUInt8) = _
    rw [expanded]
    exact congrArg (Option.map (fun k : Interpreter.Keyword => k.token.toUInt8)) hit
  refine ⟨by simp [chunkBytes, alpha, found], ?_⟩
  have contains : Spec.textKeywords.contains (Spec.expand (tokens (upper b :: name))) = true := by
    rw [expanded, reserved_mode, hit]; rfl
  change Spec.textKeywords.contains (Spec.expand (.char (char (upper b)) :: tokens name)) = true at contains
  change nextMode _ _ (.char (char (upper b)) :: tokens name) _ _ = _
  have words : Spec.textKeywords ≠ [] := by decide +kernel
  simp [nextMode, colon, alpha, words, List.contains_iff_mem.mp contains]

private theorem replace_word (start : tokenPC b = textpc%L.word)
    (hit : reserved (upper b :: name) = some k)
    (h : Tape w n i xs (out ++ [keyByte k]) target s)
    (enough : reserve + allowance xs + 2 ≤ gas) :
    Encoded w n b xs out (upper b :: name) target reserve none (exec gas (plain k) s) := by
  have notGo : upper b :: name ≠ [71,79] := by
    intro eq
    rw [eq] at hit
    change none = some k at hit
    contradiction
  obtain ⟨bytes, mode⟩ := compressed (xs := xs) (target := target) start hit
  refine ⟨_, xs, false, Nat.le_refl _, ?_, Or.inl mode.symm, ?_⟩
  · rw [resolve, ite_eq_right notGo]
  · obtain ⟨g, rfl⟩ := splitGas gas 2
    rw [bytes, plain, more (textstep%L.scanPlain _), more (textstep%L.scanPlain_4 _)]
    exact ⟨_, g, _, h.setMode false, by omega, rfl⟩

/-- Only the two-letter GO spelling can start the longer lookahead
for a spaced GO TO. Its second letter pays for the extra search. -/
theorem resolve_word (start : tokenPC b = textpc%L.word)
    (h : Candidate w n i xs out (upper b :: name) target s)
    (enough : reserve + allowance xs + 1597 + 1026 ≤ gas)
    (spaced : upper b :: name = [71,79] → reserve + allowance xs + 1597 + 1064 + 1026 ≤ gas) :
    Encoded w n b xs out (upper b :: name) target reserve (lookupName (upper b :: name))
      (exec gas textpc%L.matchKeyword_4 s) := by
  obtain ⟨_, _, _, _, _, _, first, upper_ok⟩ := first_letter b start
  obtain ⟨k, rfl⟩ := splitGas gas 1026
  have result := recognize h k
  unfold lookupName
  generalize Spec.Keyword.read (String.ofList (chars (upper b :: name))) = choice at result ⊢
  cases choice with
  | some word =>
    exact promote (matched result first (by omega)) (by simp)
  | none =>
    obtain ⟨g, t, spare, kept, go⟩ := result
    obtain ⟨l, rfl⟩ := splitGas g 1064
    have ext := recognize_reserved kept l
    rw [go]
    generalize hit : reserved (upper b :: name) = word at ext
    cases word with
    | none =>
      obtain ⟨f, u, room, ready, run⟩ := ext
      rw [run]
      exact promote (unmatched ready (name_mode upper_ok _ _) first (by omega)
        (by intro eq; have := spaced eq; omega)) (fun _ => hit)
    | some kw =>
      obtain ⟨f, u, ready, _, _, _, room, run⟩ := ext
      rw [run]
      exact replace_word start hit ready (by omega)

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Names
