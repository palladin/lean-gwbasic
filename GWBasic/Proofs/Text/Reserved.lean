import GWBasic.Proofs.Interactive.WordHandler
import GWBasic.Proofs.Text.KeywordSteps
import GWBasic.Proofs.Text.Encoding

/-! The second keyword table follows MOD. Check the actual comparison
chain, replacement bytes and branch destinations. Its names must be
exactly the reserved words of the text specification. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Names

open AArch64 Reader
open Interpreter (Keyword textKeywords)

def keyBytes (k : Keyword) : List UInt8 := k.word.toList.map (·.toNat.toUInt8)
def keyByte (k : Keyword) := k.token.toUInt8
def plain (_ : Keyword) : Int64 := textpc%L.scanPlain

local macro "reserved_checks" : term =>
  GWBasic.Proofs.Interactive.Entry.Scan.Names.checkedTable true `Checks textpc%L.scan_after_MOD
    (textKeywords.map (keyBytes · |>.length))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem reservedTable :
    Checks textpc%L.scan_after_OR keyBytes keyByte plain textpc%L.scan_after_MOD textKeywords :=
  reserved_checks

def reserved (name : List UInt8) :=
  textKeywords.find? (·.word == String.ofList (chars name))

private theorem spellings : ∀ k ∈ textKeywords, chars (keyBytes k) = k.word.toList := by
  decide +kernel

private theorem compare_keys (name : List UInt8) {ks : List Keyword} (sub : ks ⊆ textKeywords) :
    ks.find? (fun k => name == keyBytes k) =
      ks.find? (fun k => k.word == String.ofList (chars name)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have word := spellings k (sub (by simp))
    have test : (name == keyBytes k) = (k.word == String.ofList (chars name)) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, beq_iff_eq]
      constructor
      · rintro rfl; rw [word, String.ofList_toList]
      · intro eq
        apply Radix.chars_injective
        rw [word, eq, String.toList_ofList]
    rw [List.find?_cons, List.find?_cons, test, ih (fun _ m => sub (List.mem_cons_of_mem k m))]

theorem recognize_reserved {w n i xs out name target s}
    (h : Candidate w n i xs out name target s) (gas : Nat) :
    Recognized textpc%L.scan_after_OR keyBytes keyByte plain w n i xs out name target gas
      (exec (gas+1064) textpc%L.scan_after_MOD s) (reserved name) := by
  unfold reserved
  rw [← compare_keys name (List.Subset.refl _)]
  exact reservedTable.run (by decide +kernel) h gas

theorem reserved_mode (name : List UInt8) :
    Spec.textKeywords.contains (String.ofList (chars name)) = (reserved name).isSome := by
  have words : Spec.textKeywords = textKeywords.map (·.word) := by decide +kernel
  rw [words, List.contains_map, reserved, List.isSome_find?]
  congr 1
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, eq_comm]

private theorem expand_chars (cs : List Char) :
    (Spec.expand (cs.map Spec.Token.char)).toList = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, Spec.expand]
    simp [String.toList_append, ih]

theorem expanded (name : List UInt8) :
    Spec.expand (tokens name) = String.ofList (chars name) := by
  rw [← expand_chars (chars name), String.ofList_toList]
  rfl

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Names
