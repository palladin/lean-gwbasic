import GWBasic.Proofs.Text.Listing.Letters
import GWBasic.Proofs.Text.Listing.Steps

/-! Check the spelling and destination of each entry against the
loaded LIST code, including every device call in each name. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

open Core AArch64
open Kraken.AArch64 (XReg)

open Lean
open Interpreter (keywords textKeywords)

private def stepAt (pc : Nat) : Ident := mkIdent s!"textAt{pc}".toName

private def wordProof (pc size : Nat) : MacroM (TSyntax `term) := do
  let mut result ← `(Message.done _)
  for i in [:size] do
    let pos := pc + (size-i-1)*8
    result ← `(Message.byte $(stepAt pos) $(stepAt (pos+4)) (by decide +kernel)
      (by decide +kernel) $result)
  return result

private def tableProof (pc : Nat) (ks : List Interpreter.Keyword) : MacroM (TSyntax `term) := do
  let mut here := pc
  let mut entries := []
  for k in ks do
    let size := (encoded k.word).length
    let branch := here + 8 + 8*size
    entries := (here, size, branch) :: entries
    here := branch+4
  let mut result ← `(Checks.done)
  for (pos, size, branch) in entries do
    let say ← wordProof (pos+8) size
    result ← `(Checks.cons (branch := $(quote branch)) (next := $(quote (branch+4)))
      $(stepAt pos) $(stepAt (pos+4)) $say $(stepAt branch)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) $result)
  return result

local macro "firstTable" : term => tableProof textpc%L.listToken keywords
local macro "secondTable" : term => tableProof textpc%L.list_after_MOD textKeywords

set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

theorem standard : Checks textpc%L.list_after_MOD textpc%L.listToken keywords := firstTable

theorem extended : Checks textpc%L.list_after_OR textpc%L.list_after_MOD textKeywords := secondTable

def dictionary := keywords ++ textKeywords

theorem Checks.append {start middle last ks ls} (a : Checks middle start ks) (b : Checks last middle ls) :
    Checks last start (ks ++ ls) := by
  induction a with
  | done => exact b
  | cons cmp jne say exit testOk jumpOk exitOk _ ih =>
    exact .cons cmp jne say exit testOk jumpOk exitOk ih

theorem table : Checks textpc%L.list_after_OR textpc%L.listToken dictionary :=
  standard.append extended

theorem short : ∀ k ∈ dictionary, (encoded k.word).length ≤ 6 := by decide +kernel


end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
