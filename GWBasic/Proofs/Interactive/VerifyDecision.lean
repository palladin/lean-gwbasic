import GWBasic.Proofs.Interactive.Decision

/-! Read a forward comparison block from the linked image. Emit the
finite decision tree and a kernel proof for each edge using verify_pc.
Branches leaving the indicated range are the leaves of the tree. -/

namespace GWBasic.Proofs.Interactive.Entry.Verify

open GWBasic.AArch64 Machine
open Lean Elab Command

private abbrev Piece := TSyntax `term
private def literal (n : Nat) : Piece := Syntax.mkNumLit (toString n)
private def lemmaAt (pc : Nat) := mkIdent s!"at{pc}".toName

private def decision (lo hi p : Nat) (fuel : Nat) : CommandElabM (Piece × Piece) := do
  let addr := literal p
  if p < lo || p > hi then
    return (← `(Decision.stop $addr), ← `(Decision.Valid.stop))
  let fuel + 1 := fuel | throwError "Loop in comparison block at {p}"
  let some ins := program.code[p / 4]? | throwError "No instruction at {p}"
  match ins with
  | ⟨.W64, .SUB_e (base .X1) (base .X1) (.imm ⟨.int64 k, .S0⟩)⟩ =>
    let (tail, proof) ← decision lo hi (p+4) fuel
    let tree ← `(Decision.sub $addr $(literal k.toInt.toNat) $tail)
    let valid ← `(Decision.Valid.sub (fun gas s => more (gas := gas) ($(lemmaAt p) s)) $proof)
    return (tree, valid)
  | ⟨.W64, .SUBS_e zr (base r) (.imm ⟨.int64 k, .S0⟩)⟩ =>
    let reg ← match r with
      | .X1 => `(false)
      | .X8 => `(true)
      | _ => throwError "Expected X1 or X8 at {p}"
    let some ⟨.W64, .B_cond cc (.label name)⟩ := program.code[p / 4 + 1]? |
      throwError "Expected a conditional branch after {p}"
    let op ← match cc with
      | .EQ => `(Test.Op.eq)
      | .NE => `(Test.Op.ne)
      | .CC => `(Test.Op.lt)
      | .CS => `(Test.Op.ge)
      | _ => throwError "Unsupported condition after {p}"
    let some dst := program.labels.label? name | throwError "Unknown label {name}"
    let (left, hl) ← decision lo hi dst.toInt.toNat fuel
    let (right, hr) ← decision lo hi (p+8) fuel
    let tree ← `(Decision.test $addr $reg $op $(literal k.toInt.toNat) $left $right)
    let valid ← `(Decision.Valid.test
      (fun gas s => (more (gas := gas+1) ($(lemmaAt p) s)).trans
        (more (gas := gas) ($(lemmaAt (p+4)) _))) $hl $hr)
    return (tree, valid)
  | _ => throwError "Unsupported comparison at {p}"

elab "verify_decision " id:ident lo:num " .. " hi:num : command => do
  let start := lo.getNat
  let stop := hi.getNat
  unless start ≤ stop && start % 4 == 0 && stop % 4 == 0 do
    throwError "Invalid comparison block"
  let (tree, proof) ← decision start stop start ((stop - start) / 4 + 1)
  let valid := mkIdent (id.getId.appendAfter "_valid")
  elabCommand (← `(def $id : Decision := $tree))
  elabCommand (← `(theorem $valid : Decision.Valid $id := $proof))

macro "verify_decision " id:ident lo:ident " .. " hi:ident : command => do
  `(verify_decision $id:ident $(← Site.number lo):num .. $(← Site.number hi):num)

end GWBasic.Proofs.Interactive.Entry.Verify
