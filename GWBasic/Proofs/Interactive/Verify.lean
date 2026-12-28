import Lean.Elab.Command
import GWBasic.Proofs.Interactive.Steps

/-! Generate single-instruction lemmas for symbolic execution from
the linked quotation. Each result is checked against fetch. Branches
require a separate proof for the destination in the loader's labels. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64 Machine
open Kraken.AArch64 (Instr XReg)
open Lean Elab Command

namespace Verify

private abbrev Term := TSyntax `term
private abbrev M := CommandElabM

private def num (v : Nat) : Term := Syntax.mkNumLit (toString v)

private def register (r : XReg) : Term :=
  mkIdent (reprStr r).toName

private def label (name : String) : M Term := do
  let some dst := program.labels.label? name | throwError "Unknown label {name}"
  return num dst.toInt.toNat

private def step (id : Ident) (addr : Nat) (ins : Instr) : M Unit := do
  let pc := num addr
  let i := num (addr / 4)
  let next := num (addr + 4)
  let s := mkIdent `s
  let emit (dst state proof : Term) : M Unit := do
    let e ← match observe .terminal program (.ofNat addr) 0 with
      | .internal => `(Event.internal)
      | .accept => `(Event.accept)
      | .clear => `(Event.clear)
      | .tick => `(Event.tick)
      | .write _ => `(Event.write (CPU.byte (($s).get .X0)))
      | .edit => `(Event.edit)
      | .close => `(Event.close)
      | .notice _ => throwError "Unexpected notice in terminal mode"
    elabCommand (← `(theorem $id ($s : CPU.State) :
        atInstruction $pc $s = .ok ($e, located $dst $state) := by
      rw [fetch $pc (by decide)]
      exact $proof))
  let applyOp (state : Term) : M Unit := do emit next state (← `(rfl))
  let put (r : XReg) (value : Term) : M Unit := do
    applyOp (← `(CPU.State.put $s $(register r) $value))
  let get (r : XReg) : M Term := `(CPU.State.get $s $(register r))
  let imm (k : Int64) := num k.toInt.toNat
  let cmp (a : XReg) (b : Term) : M Unit := do
    applyOp (← `(compared $s $(register a) $b))
  let shifted (r : XReg) (k : Int64) : M Term := do `($(← get r) <<< ($(imm k) : Nat))
  match ins with
  | ⟨.W64, .B (.label name)⟩ =>
    let dst ← label name
    emit dst s (← `(jump { $s with pc := $pc } (n := codeSize) (i := $i)
      (target $(quote name) $dst (by decide +kernel)) (by decide)))
  | ⟨.W64, .BL (.label name)⟩ =>
    let dst ← label name
    emit dst (← `(CPU.State.put $s .X30 $next))
      (← `(call { $s with pc := $pc } (n := codeSize) (i := $i)
        (target $(quote name) $dst (by decide +kernel)) (by decide)))
  | ⟨.W64, .B_cond cc (.label name)⟩ =>
    let dst ← label name
    let (test, proof, flag) ← match cc with
      | .EQ => pure (← `((·.equal)), ← `(fun h => h.equal), ← `(($s).equal))
      | .NE => pure (← `((!·.equal)), ← `(fun h => congrArg (!·) h.equal), ← `(!($s).equal))
      | .CS => pure (← `((·.ge)), ← `(fun h => h.ge), ← `(($s).ge))
      | .CC => pure (← `((!·.ge)), ← `(fun h => congrArg (!·) h.ge), ← `(!($s).ge))
      | _ => throwError "Unsupported condition"
    let cond := mkIdent (reprStr cc).toName
    emit (← `(if $flag then $dst else $next)) s
      (← `(conditional { $s with pc := $pc } (n := codeSize) (i := $i)
        $cond $test $proof (name := $(quote name)) rfl
        (target $(quote name) $dst (by decide +kernel)) (by decide)))
  | ⟨.W64, .RET (reg r)⟩ =>
    emit (← `(CPU.returnPC $s $(register r))) s (← `(rfl))
  | ⟨.W64, .MOVZ (reg r) (.int64 k) .LSL0⟩ => put r (imm k)
  | ⟨.W64, .ORR_s (reg r) zr ⟨reg a, _, .LSL⟩⟩ => put r (← get a)
  | ⟨.W32, .LDRB (reg r) _⟩ =>
    put r (← `(CPU.widen (CPU.State.read $s $(← get .X27))))
  | ⟨.W32, .STRB (reg r) _⟩ =>
    applyOp (← `(CPU.State.write $s $(← get .X27) (CPU.byte $(← get r))))
  | ⟨.W64, .ADD_e (base .X27) (base .X25) (.ext ⟨⟨.W32, reg a⟩, ⟨.UXTH, .E0⟩⟩)⟩ =>
    put .X27 (← `(mask $(← get a)))
  | ⟨.W64, .ADD_e (base r) (base a) (.imm ⟨.int64 k, .S0⟩)⟩ =>
    put r (← `($(← get a) + $(imm k)))
  | ⟨.W64, .SUB_e (base r) (base a) (.imm ⟨.int64 k, .S0⟩)⟩ =>
    put r (← `($(← get a) - $(imm k)))
  | ⟨.W64, .SUBS_e zr (base a) (.imm ⟨.int64 k, .S0⟩)⟩ => cmp a (imm k)
  | ⟨.W64, .ADD_s (reg r) (reg a) ⟨reg b, k, .LSL⟩⟩ =>
    put r (← `($(← get a) + $(← shifted b k)))
  | ⟨.W64, .SUB_s (reg r) (reg a) ⟨reg b, k, .LSL⟩⟩ =>
    put r (← `($(← get a) - $(← shifted b k)))
  | ⟨.W64, .SUBS_s zr (reg a) ⟨reg b, k, .LSL⟩⟩ => cmp a (← shifted b k)
  | ⟨.W64, .UMULH (reg r) (reg a) (reg b)⟩ =>
    put r (← `(CPU.highProduct $(← get a) $(← get b)))
  | ⟨.W64, .MADD (reg r) (reg a) (reg b) zr⟩ =>
    put r (← `($(← get a) * $(← get b)))
  | ⟨.W64, .MADD (reg r) (reg a) (reg b) (reg c)⟩ =>
    put r (← `($(← get a) * $(← get b) + $(← get c)))
  | ⟨.W64, .MSUB (reg r) (reg a) (reg b) (reg c)⟩ =>
    put r (← `($(← get c) - $(← get a) * $(← get b)))
  | ⟨.W64, .UDIV (reg r) (reg a) (reg b)⟩ => put r (← `($(← get a) / $(← get b)))
  | _ => throwError "Unsupported instruction at {addr}"

syntax "verify_pc " num (" .. " num)? : command

elab_rules : command
  | `(verify_pc $lo:num $[.. $hi:num]?) => do
    let start := lo.getNat
    let stop := hi.map TSyntax.getNat |>.getD start
    if start % 4 != 0 || stop % 4 != 0 || stop < start then
      throwError "Expected increasing, aligned program counters"
    for addr in [start : stop + 1 : 4] do
      let some ins := program.code[addr / 4]? | throwError "Invalid PC {addr}"
      step (mkIdent s!"at{addr}".toName) addr ins

macro "verify_pc " lo:ident " .. " hi:ident : command => do
  `(verify_pc $(← Site.number lo):num .. $(← Site.number hi):num)

macro "verify_pc " x:ident : command => do
  `(verify_pc $(← Site.number x):num)

end Verify
end GWBasic.Proofs.Interactive.Entry
