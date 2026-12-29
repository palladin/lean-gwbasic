import GWBasic.Proofs.Interactive.KeywordCode

namespace GWBasic.Proofs.Interactive.Entry.Scan.Names

open Lean

private def proofAt (pc : Nat) := mkIdent s!"at{pc}".toName

private def compareProof (pc size : Nat) : MacroM (TSyntax `term) := do
  let mut letters ← `(Letters.done)
  for i in [:size] do
    let a := pc + 12 + (size - i - 1) * 20
    letters ← `(Letters.cons (advance := $(quote (a+16))) (next := $(quote (a+20)))
      (by
        intro gas s
        rw [more ($(proofAt a) _), more ($(proofAt (a+4)) _), get_put, ite_eq_left rfl,
          read_put, more ($(proofAt (a+8)) _), more ($(proofAt (a+12)) _)]
        rfl)
      (fun gas s => more (gas := gas) ($(proofAt (a+16)) s))
      $letters)
  `(Compare.mk (start := $(quote (pc+8))) (first := $(quote (pc+12)))
    (by
      intro gas s
      rw [more ($(proofAt pc) _), more ($(proofAt (pc+4)) _)]
      rfl)
    (fun gas s => more (gas := gas) ($(proofAt (pc+8)) s))
    $letters)

macro "verify_compare " pc:ident size:num : term => do
  compareProof (← Site.number pc).getNat size.getNat

private def replacementProof (pc : Nat) : MacroM (TSyntax `term) :=
  `(by
    intro gas s
    rw [more ($(proofAt pc) _), more ($(proofAt (pc+4)) _), more ($(proofAt (pc+8)) _),
      more ($(proofAt (pc+12)) _), more ($(proofAt (pc+16)) _)]
    simp only [get_put, get_write, substituted, ite_true,
      ite_eq_right (show Kraken.AArch64.XReg.X1 ≠ .X14 by decide),
      ite_eq_right (show Kraken.AArch64.XReg.X27 ≠ .X14 by decide),
      ite_eq_right (show Kraken.AArch64.XReg.X27 ≠ .X1 by decide)]
    rfl)

local macro "keyword_checks" : term => do
  let mut here := pc%L.matchKeyword_4
  let mut entries := []
  for k in Spec.Keyword.all do
    let size := (spelling k).length
    let hit := here + 12 + 20 * size
    let miss := hit + 20
    entries := (here, size, hit, miss) :: entries
    here := miss
  let mut result ← `(Table.done)
  for (pc, size, hit, miss) in entries do
    let test ← compareProof pc size
    let store ← replacementProof hit
    result ← `(Table.cons (hit := $(quote hit)) (miss := $(quote miss)) $test $store $result)
  return result

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem table : Table pc%L.matchKeyword_4 Spec.Keyword.all := keyword_checks

end GWBasic.Proofs.Interactive.Entry.Scan.Names
