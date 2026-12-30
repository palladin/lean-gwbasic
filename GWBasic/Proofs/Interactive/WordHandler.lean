import GWBasic.Proofs.Interactive.Destination

/-! Finish a whole word. The central result combines the negative
lookup, spaced GO TO, the two literal modes and ordinary keywords. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Reader (chars tokens)
open Spec.Tokenizer (chunk nextMode)

abbrev Names.tryGO : Int64 := pc%L.scan_after_MOD
abbrev Extended.Names.tryGO : Int64 := textpc%L.scan_after_OR

variable {w : Environment} {n i gas reserve : Nat} {xs out name : List UInt8}
  {target : Bool} {s : CPU.State} {b : UInt8}

both_images
namespace Names

def Resolved (w : Environment) (n : Nat) (b : UInt8) (xs out name : List UInt8)
    (target : Bool) (reserve : Nat) (choice : Option Spec.Keyword) (run : Outcome) : Prop :=
  ∃ (ts : Spec.Code) (tail : List UInt8) (actual : Bool), tail.length ≤ xs.length ∧
    resolve name xs choice = (ts, chars tail) ∧ ModeOK (nextMode target (char b) ts (chars tail)) actual tail ∧
    Reached w n tail (out ++ ts.flatMap tokenBytes) actual pc%L.scan (reserve + allowance tail) run

theorem unmatched (h : Candidate w n i xs out name target s)
    (ordinary : nextMode target (char b) (tokens name) (chars xs) = target)
    (first : char b ≠ '?') (small : reserve + allowance xs + 13 ≤ gas)
    (enough : name = [71,79] → reserve + allowance xs + 1597 ≤ gas) :
    Resolved w n b xs out name target reserve none (exec gas tryGO s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 13
  obtain ⟨g, t, room, ready, run⟩ := compareGO.run h (by decide) k
  change exec (k+13) tryGO s = _ at run
  rw [run]
  by_cases go : name = [71,79]
  · specialize enough go
    subst name
    rw [ite_eq_left rfl]
    obtain ⟨choice, spec, sub, result⟩ := Go.check ready (gas := g) (reserve := reserve) (by omega)
    cases choice with
    | none =>
      refine ⟨tokens [71,79], xs, target, Nat.le_refl _, ?_, Or.inl ordinary.symm, ?_⟩
      · rw [resolve, ite_eq_left rfl, spec]; rfl
      · rw [packed_chars]; exact result
    | some tail =>
      refine ⟨[.keyword .goTo], tail, true, (sub _ rfl).length_le, ?_, ?_, ?_⟩
      · rw [resolve, ite_eq_left rfl, spec]; rfl
      · rw [keyword_mode first]; exact Or.inl rfl
      · rw [show [Spec.Token.keyword .goTo].flatMap tokenBytes = [137] by decide +kernel]
        exact result
  · rw [ite_eq_right go]
    refine ⟨tokens name, xs, target, Nat.le_refl _, ?_, Or.inl ordinary.symm, ?_⟩
    · rw [resolve, ite_eq_right go]
    · rw [packed_chars]
      exact ⟨_, g, _, ready.toTape, by omega, rfl⟩

private theorem remark (h : Tape w n i xs (out ++ [keywordByte .rem]) target s)
    (enough : reserve + allowance xs + 1597 ≤ gas) :
    Resolved w n b xs out name target reserve (some .rem) (exec gas pc%L.literalTail s) := by
  unfold allowance at enough
  obtain ⟨g, rfl⟩ : ∃ g, gas = g + 4 + xs.length * 9 := ⟨gas-(4+xs.length*9), by omega⟩
  obtain ⟨j, k, t, ready, left, run⟩ := literal h g
  refine ⟨.keyword .rem :: tokens xs, [], target, Nat.zero_le _, rfl, Or.inr (Or.inl rfl),
    j, k, t, ?_, ?_, run⟩
  · rw [List.flatMap_cons, packed_chars, ← List.append_assoc]
    exact ready
  · change reserve + 0 ≤ k; omega

private theorem data (h : Tape w n i xs (out ++ [keywordByte .data]) target s)
    (enough : reserve + allowance xs + 1597 ≤ gas) :
    Resolved w n b xs out name target reserve (some .data) (exec gas pc%L.dataFields s) := by
  unfold allowance at enough
  obtain ⟨g, rfl⟩ : ∃ g, gas = g + 6 + xs.length * 12 := ⟨gas-(6+xs.length*12), by omega⟩
  obtain ⟨seen, rest, parts, spec, j, k, t, ready, left, run⟩ := data_scan h false g
  have length := congrArg List.length parts
  rw [List.length_append] at length
  refine ⟨.keyword .data :: tokens seen, rest, target, by omega, ?_, data_mode spec,
    j, k, t, ?_, ?_, run⟩
  · rw [resolve, spec]; rfl
  · rw [List.flatMap_cons, packed_chars, ← List.append_assoc]; exact ready
  · unfold allowance; omega

private theorem regular {keyword : Spec.Keyword}
    (h : Tape w n i xs (out ++ [keywordByte keyword]) target s)
    (first : char b ≠ '?') (notRem : keyword ≠ .rem) (notData : keyword ≠ .data)
    (notElse : keyword ≠ .otherwise)
    (enough : reserve + allowance xs + 1597 ≤ gas) :
    Resolved w n b xs out name target reserve (some keyword) (exec gas (afterKeyword keyword) s) := by
  by_cases jump : keyword.mayJump = true
  · refine ⟨[.keyword keyword], xs, destination xs, Nat.le_refl _, ?_, ?_, ?_⟩
    · cases keyword <;> first | rfl | contradiction
    · rw [keyword_mode first, ite_eq_left jump]; exact Or.inl rfl
    · have pc : afterKeyword keyword = pc%L.scanDestination := by
        cases keyword <;> first | rfl | contradiction | cases jump
      rw [pc]
      exact destination_correct h (by omega)
  refine ⟨[.keyword keyword], xs, keyword.expectsLine, Nat.le_refl _, ?_, ?_, ?_⟩
  · cases keyword <;> first | rfl | contradiction
  · rw [keyword_mode first, ite_eq_right jump]; exact Or.inl rfl
  · have pc : afterKeyword keyword = if keyword.expectsLine then pc%L.scanTarget else pc%L.scanPlain := by
      cases keyword <;> first | rfl | contradiction | exact absurd rfl jump
    rw [pc, show [Spec.Token.keyword keyword].flatMap tokenBytes = [keywordByte keyword] from rfl]
    obtain ⟨k, rfl⟩ := splitGas gas 2
    cases keyword.expectsLine
    · rw [ite_eq_right (by decide), more (step%L.scanPlain _), more (step%L.scanPlain_4 _)]
      exact ⟨_, k, _, h.setMode false, by omega, rfl⟩
    · rw [ite_eq_left rfl, more (step%L.scanTarget _)]
      exact ⟨_, k+1, _, h.setMode true, by omega, rfl⟩

theorem matched {keyword : Spec.Keyword} {k : Nat} {run : Outcome}
    (result : Result w n i xs out name target k run (some keyword))
    (first : char b ≠ '?') (enough : reserve + allowance xs + 1597 ≤ k) :
    Resolved w n b xs out name target reserve (some keyword) run := by
  obtain ⟨g, t, kept, pos, val, cap, spare, go⟩ := result
  rw [go]
  by_cases rem : keyword = .rem
  · subst keyword
    exact remark kept (by omega)
  by_cases dat : keyword = .data
  · subst keyword
    exact data kept (by omega)
  by_cases other : keyword = .otherwise
  · subst keyword
    refine ⟨[.char ':', .keyword .otherwise], xs, destination xs, Nat.le_refl _, rfl, Or.inl rfl, ?_⟩
    rw [show [Spec.Token.char ':', .keyword .otherwise].flatMap tokenBytes =
      [58, 161] by change [58, keywordByte .otherwise] = _; rw [else_byte]]
    exact else_correct kept pos val cap (by omega)
  exact regular kept first rem dat other (by omega)

end Names
end_images

namespace Names

private theorem resolveName (h : Candidate w n i xs out name target s)
    (ordinary : nextMode target (char b) (tokens name) (chars xs) = target)
    (first : char b ≠ '?') (enough : reserve + allowance xs + 1597 + 1026 ≤ gas) :
    Resolved w n b xs out name target reserve (lookupName name) (exec gas pc%L.matchKeyword_4 s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 1026
  have result := recognize h k
  unfold lookupName
  generalize he : Spec.Keyword.read (String.ofList (chars name)) = choice at result ⊢
  cases choice with
  | none =>
    obtain ⟨g, t, spare, kept, go⟩ := result
    rw [go]
    exact unmatched kept ordinary first (by omega) (by intro; omega)
  | some keyword =>
    exact matched result first (by omega)

set_option maxRecDepth 8192 in
theorem correct : Handler pc%L.word := by
  intro w n i b xs out target s gas reserve h pc val enough
  obtain ⟨_, _, _, _, _, _, start, upper⟩ := first_letter b pc
  let size := (xs.takeWhile nameChar).length
  let tail := xs.drop size
  have count : size ≤ xs.length := (List.takeWhile_prefix _).length_le
  have length : (takeName b xs).length = size + 1 := rfl
  have drop : tail.length = xs.length - size := List.length_drop
  unfold allowance at enough
  rw [List.length_cons] at enough
  obtain ⟨k, rfl⟩ : ∃ k, gas = k + 1 + (takeName b xs).length * 21 + 1 :=
    ⟨gas - ((size+1)*21+2), by omega⟩
  obtain ⟨j, g, t, room, ready, run⟩ := read h val k
  have budget : reserve + 4 + allowance tail + 1597 + 1026 ≤ g := by
    unfold allowance; omega
  have ordinary : nextMode target (char b) (tokens ((takeName b xs).map Scan.upper)) (chars tail) = target :=
    name_mode upper target _
  obtain ⟨ts, rest, actual, bound, spec, mode, go⟩ := resolveName ready ordinary start budget
  rw [run]
  refine ⟨ts, rest, false, Nat.le_trans bound (by rw [List.length_drop]; omega),
    ?_, actual, exec g pc%L.matchKeyword_4 t, mode, go, rfl⟩
  have eq := word_spec pc xs target
  dsimp only at eq
  rw [spec] at eq
  exact eq

end Names

end GWBasic.Proofs.Interactive.Entry.Scan
