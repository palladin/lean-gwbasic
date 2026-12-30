import GWBasic.Proofs.Interactive.KeywordCode

namespace GWBasic.Proofs.Interactive.Entry.Scan.Names

open Lean

private def proofAt (text : Bool) (pc : Nat) : Ident :=
  mkIdent (if text then s!"textAt{pc}" else s!"at{pc}").toName

private def compareProof (text : Bool) (pc size : Nat) : MacroM (TSyntax `term) := do
  let step := mkIdent `more
  let mut letters ← `($(mkIdent `Letters.done):ident)
  for i in [:size] do
    let a := pc + 12 + (size - i - 1) * 20
    letters ← `($(mkIdent `Letters.cons):ident (advance := $(quote (a+16))) (next := $(quote (a+20)))
      (by
        intro gas s
        rw [$step:ident ($(proofAt text a) _), $step:ident ($(proofAt text (a+4)) _), get_put, ite_eq_left rfl,
          read_put, $step:ident ($(proofAt text (a+8)) _), $step:ident ($(proofAt text (a+12)) _)]
        rfl)
      (fun gas s => $step:ident (gas := gas) ($(proofAt text (a+16)) s))
      $letters)
  `($(mkIdent `Compare.mk):ident (start := $(quote (pc+8))) (first := $(quote (pc+12)))
    (by
      intro gas s
      rw [$step:ident ($(proofAt text pc) _), $step:ident ($(proofAt text (pc+4)) _)]
      rfl)
    (fun gas s => $step:ident (gas := gas) ($(proofAt text (pc+8)) s))
    $letters)

macro "verify_compare " pc:ident size:num : term => do
  compareProof false (← Site.number pc).getNat size.getNat

macro "verify_text_compare " pc:ident size:num : term => do
  match Text.Block.address pc with
  | .error msg => Macro.throwErrorAt pc msg
  | .ok addr => compareProof true addr size.getNat

private def replacementProof (text : Bool) (pc : Nat) : MacroM (TSyntax `term) := do
  let step := mkIdent `more
  `(by
    intro gas s
    rw [$step:ident ($(proofAt text pc) _), $step:ident ($(proofAt text (pc+4)) _), $step:ident ($(proofAt text (pc+8)) _),
      $step:ident ($(proofAt text (pc+12)) _), $step:ident ($(proofAt text (pc+16)) _)]
    simp only [get_put, get_write, $(mkIdent `substituted):ident, ite_true,
      ite_eq_right (show Kraken.AArch64.XReg.X1 ≠ .X14 by decide),
      ite_eq_right (show Kraken.AArch64.XReg.X27 ≠ .X14 by decide),
      ite_eq_right (show Kraken.AArch64.XReg.X27 ≠ .X1 by decide)]
    rfl)

def checkedTable (text : Bool) (tableName : Name) (start : Nat)
    (sizes : List Nat) : MacroM (TSyntax `term) := do
  let mut here := start
  let mut entries := []
  for size in sizes do
    let hit := here + 12 + 20 * size
    let miss := hit + 20
    entries := (here, size, hit, miss) :: entries
    here := miss
  let last := mkIdent (tableName ++ `done)
  let cons := mkIdent (tableName ++ `cons)
  let mut result ← `($last:ident)
  for (pc, size, hit, miss) in entries do
    let test ← compareProof text pc size
    let store ← replacementProof text hit
    result ← `($cons:ident (hit := $(quote hit)) (miss := $(quote miss)) $test $store $result)
  return result

local macro "keyword_checks" : term =>
  checkedTable false `Checks pc%L.matchKeyword_4 (Spec.Keyword.all.map (spelling · |>.length))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem table : Table pc%L.matchKeyword_4 Spec.Keyword.all := keyword_checks

end GWBasic.Proofs.Interactive.Entry.Scan.Names

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Names

local macro "text_keyword_checks" : term =>
  GWBasic.Proofs.Interactive.Entry.Scan.Names.checkedTable true `Checks textpc%L.matchKeyword_4
    (Spec.Keyword.all.map (spelling · |>.length))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem table : Table textpc%L.matchKeyword_4 Spec.Keyword.all := text_keyword_checks

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Names
