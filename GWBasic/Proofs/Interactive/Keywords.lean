import GWBasic.Proofs.Interactive.Storage

/-! The two keyword lookups use different tables. Show that any
candidate word selects the same token and subsequent scanner mode. -/

namespace GWBasic.Proofs.Interactive

def nextLabel (k : Spec.Keyword) : String :=
  match k with
  | .rem => "literalTail"
  | .data => "dataFields"
  | .otherwise => "scanElse"
  | .goSub | .returnSub | .thenDo => "scanDestination"
  | _ => if k.expectsLine then "scanTarget" else "scanPlain"

private def sourceEntry (k : Spec.Keyword) :=
  (k.spelling, keywordByte k, nextLabel k)

private def machineEntry (k : AArch64.Interpreter.Keyword) :=
  (k.word, k.token.toUInt8, k.scanNext)

private theorem table :
    Spec.Keyword.all.map sourceEntry = AArch64.Interpreter.keywords.map machineEntry := by
  decide +kernel

/-- This includes the negative case when the word is a name. The
result concerns the tables used to construct the quotation. -/
theorem keyword_lookup (word : String) :
    (Spec.Keyword.read word).map (fun k => (keywordByte k, nextLabel k)) =
    (AArch64.Interpreter.keywords.find? (·.word == word)).map
      (fun k => (k.token.toUInt8, k.scanNext)) := by
  have h := congrArg (fun rows : List (String × UInt8 × String) =>
    (rows.find? (·.1 == word)).map Prod.snd) table
  simp only [List.find?_map, Option.map_map] at h
  exact h

theorem keyword_high (k : Spec.Keyword) : 128 ≤ (keywordByte k).toNat := by
  cases k <;> decide +kernel

theorem keyword_read (k : Spec.Keyword) : Spec.Keyword.read k.spelling = some k := by
  cases k <;> decide +kernel

private theorem unique :
    ∀ x ∈ Spec.Keyword.all, ∀ y ∈ Spec.Keyword.all, keywordByte x = keywordByte y → x = y := by
  decide +kernel

theorem keywordByte_injective {x y : Spec.Keyword} (h : keywordByte x = keywordByte y) :
    x = y :=
  unique x (by cases x <;> decide) y (by cases y <;> decide) h

end GWBasic.Proofs.Interactive
