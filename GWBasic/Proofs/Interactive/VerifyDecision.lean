import GWBasic.Proofs.Interactive.Decision

/-! Read a forward comparison block from the linked image. Emit the
finite decision tree and a kernel proof for each edge using verify_pc.
Branches leaving the indicated range are the leaves of the tree. -/

namespace GWBasic.Proofs.Interactive.Entry.Verify

open GWBasic.AArch64 Machine
open Lean Elab Command

private abbrev Piece := TSyntax `term
private def literal (n : Nat) : Piece := Syntax.mkNumLit (toString n)
private def lemmaAt (text : Bool) (pc : Nat) :=
  mkIdent (if text then s!"textAt{pc}" else s!"at{pc}").toName

private def decision (image : Machine.Image) (text : Bool) (lo hi p : Nat) (fuel : Nat) : CommandElabM (Piece × Piece) := do
  let addr := literal p
  let advance := mkIdent `more
  if p < lo || p > hi then
    return (← `(Decision.stop $addr), ← `(Decision.Valid.stop))
  let fuel + 1 := fuel | throwError "Loop in comparison block at {p}"
  let some ins := image.code[p / 4]? | throwError "No instruction at {p}"
  match ins with
  | ⟨.W64, .SUB_e (base .X1) (base .X1) (.imm ⟨.int64 k, .S0⟩)⟩ =>
    let (tail, proof) ← decision image text lo hi (p+4) fuel
    let tree ← `(Decision.sub $addr $(literal k.toInt.toNat) $tail)
    let valid ← `(Decision.Valid.sub (fun gas s => $advance (gas := gas) ($(lemmaAt text p) s)) $proof)
    return (tree, valid)
  | ⟨.W64, .SUBS_e zr (base r) (.imm ⟨.int64 k, .S0⟩)⟩ =>
    let reg ← match r with
      | .X1 => `(false)
      | .X8 => `(true)
      | _ => throwError "Expected X1 or X8 at {p}"
    let some ⟨.W64, .B_cond cc (.label name)⟩ := image.code[p / 4 + 1]? |
      throwError "Expected a conditional branch after {p}"
    let op ← match cc with
      | .EQ => `(Test.Op.eq)
      | .NE => `(Test.Op.ne)
      | .CC => `(Test.Op.lt)
      | .CS => `(Test.Op.ge)
      | _ => throwError "Unsupported condition after {p}"
    let some dst := image.labels.label? name | throwError "Unknown label {name}"
    let (left, hl) ← decision image text lo hi dst.toInt.toNat fuel
    let (right, hr) ← decision image text lo hi (p+8) fuel
    let tree ← `(Decision.test $addr $reg $op $(literal k.toInt.toNat) $left $right)
    let valid ← `(Decision.Valid.test
      (fun gas s => ($advance (gas := gas+1) ($(lemmaAt text p) s)).trans
        ($advance (gas := gas) ($(lemmaAt text (p+4)) _))) $hl $hr)
    return (tree, valid)
  | _ => throwError "Unsupported comparison at {p}"

elab "verify_decision " id:ident lo:ident " .. " hi:ident : command => do
  let text := (`GWBasic.Proofs.Interactive.Entry.Scan.Extended).isPrefixOf (← getCurrNamespace)
  let image := if text then GWBasic.Proofs.Text.ImageIndex.code else program
  let start ← ofExcept (Site.resolveIn image lo.getId.eraseMacroScopes)
  let stop ← ofExcept (Site.resolveIn image hi.getId.eraseMacroScopes)
  unless start ≤ stop && start % 4 == 0 && stop % 4 == 0 do
    throwError "Invalid comparison block"
  let (tree, proof) ← decision image text start stop start ((stop - start) / 4 + 1)
  let valid := mkIdent (id.getId.appendAfter "_valid")
  let run := mkIdent `exec
  elabCommand (← `(def $id : Decision := $tree))
  elabCommand (← `(theorem $valid : Decision.Valid $run $id := $proof))

end GWBasic.Proofs.Interactive.Entry.Verify
